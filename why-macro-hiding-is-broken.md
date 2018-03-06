# The seek problem

(In the expansion trees below, I write `->` for a single macro step and
`=>` to mean "expands to" (but note it might be partial expansion if
there is a stop list). I write `_` for terms I don't care to name. The
trees omit contextual information like environments and stop lists and
lift targets and so on.)

## Normal expansion

Suppose `eH` is a use of an opaque macro. That is, we want to hide the
expansion of `eH`, but we want to show the expansions of the visible
subterms of `eH`. In particular, when we get to `eS`, we need to check
 - whether `eS` is a visible subterm of `eH`, and if so
 - where in `eH` it occurred (so we can update that part of `eH` with
   subsequent expansion steps)

That is the seek problem.


                          eS => _
                          -------
                            ...
                         ---------
        eH -> eH'        eH' => _
        --------------------------
                  eH => _

At this point, one solution is just to remember `eH`, and go looking for
`eS` in `eH` and calculate the path during the search. (If `eH` is large
then repeatedly searching through it might be slow, though.)

## Macro hiding is intensional, not extensional

We only want to show sub-expansions that originate from terms in `eH`, not
expansions from terms that "look the same", even for notions of "the same"
finer than S-expression equality.

On the other hand, we do want to track the changes that terms in `eH` undergo
during macro expansion so we don't lose them. The "intension" of a visible term
is not a syntax object but an evolutionary chain of syntax objects.

## Scopes (or marks and renames, originally)

If `eS` occurs under a lambda with respect to `eH'`, it cannot possibly be
identical to a subterm of `eH`, because lambda adds a scope to its
body. But we still want to show it, if it originated as a subterm of
eH.

We could keep the same representation and update subterm that got the
scope added. But, it's also possible that the term evades the new
scope (??). So it would be best to keep the old term
around too. A hash mapping subterms to paths would be one solution; we
could just add the new subterms to the table.

## Pre-expansion and re-expansion

        eH -> _                        eS => _
        -------                        -------
          ...                            ...
       ---------                       -------
       e1 => e1'      e2 = f(e1')      e2 => _
       ----------------------------------------
                        e0 => _

Since in a way the "out of the ordinary" part is the first expansion
and not the second, I'll label the first one "pre-expansion".

Pre-expansion happens all the time in the macro expander. Macros can
do it by calling local-expand and then using the result (or parts
thereof) in their own expansion. Modules head-expand forms in pass 1
to uncover definitions, requires, and provides; in pass 2 they go back
to expand the expressions. Internal definition contexts behave
similarly, but they transform the pre-expansion results into
lets/letrecs/etc before re-expanding.

It's not obvious how macro hiding should interact with
pre-expansion. Here are a few possibilities:

1. macro hiding is disabled for the whole pre-expansion tree

This ensures that it is feasible to show the transformation from `e1'`
to `e2` (whether for a macro or a primitive form), but it also means
you'll see lots of defines turn into define-values when you expand a
module, for example.

2. if anything is hidden in pre-expansion, carry over the "hiding
   state" to the second tree (whatever that means)

This generally makes it infeasible to show the f transformation as a
step. It also means that "hiding state" must flow down the tree too,
rather than only up.

IIRC, the macro stepper currently does (2) if the `e0` expansion is in
hidden mode (either because e0 is an opaque macro or because we're
already in hidden mode when we get to `e0` and `e0` is not a visible
subterm) and (1) in visible mode.

The macro stepper currently represents the "hiding state" (really, the
visible subterms) in two different ways. Going "up" the tree it's
represented as a hash mapping syntax objects to paths. Going "down"
the tree, the reasons for needing multiple terms at a particular path
no longer applies, and the mapping to paths must be updated on the way
down as (visible) primitive syntactic forms place expansion results in
contexts. So the downward hiding state essentially coincides with the
"visible" current term (which the macro stepper must compute anyway).

## Adding "dye packs" (syntax-protect)

This is the change that broke macro hiding, and it did so because it
invalidated macro stepper's visible-terms representations.

Consider the following macro:

    (define-syntax (m1 stx)
      (syntax-case stx ()
        [(m1 x e)
         #`(lambda (x) #,(syntax-protect #'(f e)))]))

(Below, I'll write `<e>` for the term e wrapped in a dye pack, and `e^s`
for `e` with the scope `s` added.)

Consider the following partial expansion of `(m1 eS)`:

    (m1 e) -> (lambda (x) <(f e)>) -> (#%plain-lambda (x^s) <(f^s e^s)>^s)

Suppose we want to hide `m1`. Then `e` should be considered a visible
subterm. If we try to track the visible subterms eagerly, though,
we have to update `e` to `e^s`, but the renaming the macro stepper
receives from `#%plain-lambda` is `<(f e)>` to `<(f^s e^s)>^s`.

(If scope propagation and arming/disarming interact with intensional
equality in just the right way---and I think they do---then just fully
disarming the before and after renaming terms might "work" some of the
time. But I tried it and didn't see an improvement.)

Since we can't eagerly update the goal (the visible terms) with the
renaming, we need to somehow until the macro expander disarms the
armed terms again and then go back and interpret the renaming.

The steps to a solution are

1. Collect all of the relevant actions performed by the macro
expander. Many are already collected, like adding/toggling scopes. But
arm and disarm steps currently are not gathered.

2. Devise a new representation of visible terms. See the next section
for a solution sketch.

3. Change the macro stepper to use the new representation. The
entirety of the macro stepper depends on this, so this will be a lot
of work.


# An algebra for visible terms

(Below I use brackets (`[]`) both for lists and for quasiquotation of terms.
The meaning should usually be clear from context.)

Some preliminaries: types for terms and paths within a term.

    type Term = ....
    type Path = [PathPart]
    data PathPart = Car | Cdr
    -- path order: for the sake of concreteness, let's say outermost-first
    -- that is, the path (Car::p') means take the car and then follow path p'
    termAt : Term -> Path -> Term

The point is to define a type `VT` to represent the visible terms and
an operation `seek` that checks whether a particular term is visible
(and if so, where). There is a constructor of `VT` for the inital
hidden term; other constructors correspond to events that happen in
macro expansion that update our notion of what to look for.

    -- VT represents the "visible subterms" of a hidden macro use
    -- (possibly after it has been updated from other expansions)
    data VT =
    | Term(Term)
    | AddScope(Term to Term, Term)
    | Arm(Term to Term, Term)
    | Disarm(Term to Term, Term)
    | ... -- whatever else is needed

The base case just searches within a term. This variant could be
optimized as a hash table.

## Attempt 1

    seek : Term -> VT -> Maybe Path

    seek eS Term(eH) = return path    when eS occurs in eS at path
                     = fail           otherwise

    seek eS AddScope(e to e', vt)
      = do { path1 <- seek eS Term(e')
             path2 <- seek e' vt
             return path2 ++ path1 }
        `disj` (seek eS vt)

Alas, the `AddScope` case is no good. It might be the case that the renamed term is "bigger than" (ie is not a subterm of) the visible term in `vt`---causing `path2 <- seek e' vt` to fail---but the subterm of `e'` corresponding to `eS` *is* a subterm of `vt`. For example: `seek [e] AddScope([(x eS)] to [(x^s e^s)^s], term([(m e)])`.

## Attempt 2

We fix the `AddScope` case by narrowing the term to search for in the parent `vt`.

    seek eS AddScope(e to e', vt)
      = do { path1 <- seek eS Term(e')
             path2 <- seek (termAt e path1) vt
             return path2 }
        `disj` (seek eS vt)

What if the rename (`e to e'`) involves armed terms? We can't go searching within an armed term (or rather, if we do we won't find anything), so we need to make arm and disarm cancel out.

    seek eS Arm(e to eA, vt)
      = do { path1 <- seek eS Term(eA)   -- path1 <- (if eS = eA then return [] else fail)
             path2 <- seek e vt
             return path2 ++ path1 }
        `disj` (seek eS vt)

    seek eS Disarm(eA to eDA, vt)
      = do { path1 <- seek sS Term(eDA)
             path2 <- seek eA vt
             return path2 ++ path1 }
        `disj` (seek eS vt)

Unfortunately, this doesn't work either. The arm and disarm may cancel, but together they still propagate back a search for a term that doesn't occur in the base term. Consider this example:

    seek e^s Disarm( [<(f^s e^s)^s>] to [(f^s e^s)^s],
               AddScope( [<(f e)>] to [<(f^s e^s)^s>],
                 Arm( [(f e)] to [<(f e)>],
                   Term( [(m e)] ))))

This time we can't fix the problem by eagerly narrowing the search, because of the armed intermediate term. Instead, we need to delay the narrowing obligation incurred by `Disarm` until it can be discharged by `Arm`. (We need to apply the delayed narrowing immediately after the `Arm`, not immediately before the `Term`. What if there were a renaming between them? Need to narrow to search the renaming.)

So we need to revisit the signature of `seek` to allow for delayed narrowings. But first, we should consider the following additional complications:
1. `Arm`s and `Disarm`s don't have to balance. We could arm the same term twice and disarm it once.
2. Nesting is also possible: an armed term might have an armed subterm; they must be disarmed separately.
3. The macro expander has a powerful inspector that disarms all dye packs. But a macro with a weak inspector might
   only disarm some of a term's dye packs.

On the other hand, the macro expander never emits a rename for terms *within* an armed term without first disarming it. So at least we don't have to worry about that case.

Point 1 (unbalanced) suggests an additional branch in the search. Point 2 (nesting) suggests that we should add a stack of delayed narrowings rather than just one. I intend to ignore point 3 for now, but it might get resolved automatically as a consequence of point 1.

Here's an example with nested arming:

    seek e' Disarm  ( [<f' e'>'] to [(f' e')'],
            Disarm  ( [<g' <f' e'>'>'] to [(g' <f' e'>')'],
            AddScope( [<g <f e>>] to [<g' <f' e'>'>'],
            Arm     ( [(g <f e>)] to [<g <f e>>],
            Arm     ( [(f e)] to [<f e>],
            Term    ( [(m e)] ))))))

## Attempt 3

...
