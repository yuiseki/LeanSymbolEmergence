/-
Copyright (c) 2026 yuiseki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LeanSymbolEmergence.Emergence.Minimal

/-!
# Exact rational computation for the minimal model

The definitions of the library are executable over `ℚ`.  The `#guard` commands below
*run* the definitions and compare the results; they are a check of the definitions by
computation, independent of the proofs.  The `example`s that follow are the
corresponding kernel-checked theorems, specialized to `ℚ`.

Nothing here is used by the library.
-/

namespace SymbolEmergence.Examples

open SymbolEmergence.Minimal

/-- The joint posterior over the four sign systems at `ε = 1/4`. -/
def post : SignSystem → ℚ := posterior prior (likA (1 / 4) * likB (1 / 4))

/-! ### Computation -/

#guard probDistinct (prior : SignSystem → ℚ) = 1 / 2
#guard probDistinct (posterior prior (likA (1 / 4 : ℚ))) = 4 / 7
#guard probDistinct post = 16 / 25

-- The posterior of each of the four sign systems: merging ones 9/50, distinguishing 8/25.
#guard post (fun _ => false) = 9 / 50
#guard post (fun _ => true) = 9 / 50
#guard post (fun x => x) = 8 / 25
#guard post (fun x => !x) = 8 / 25

-- The marginal likelihoods, with the local dictionary summed out.
#guard likA (1 / 4 : ℚ) (fun _ => false) = 3 / 16
#guard likA (1 / 4 : ℚ) (fun x => x) = 1 / 4
#guard likB (1 / 4 : ℚ) (fun x => x) = 1 / 4

-- One exchange of the naming game leaves the joint posterior fixed, entry by entry.
#guard ∀ s : SignSystem,
  (Matrix.vecMul post (exchangeKernel (speakerOf prior (likA (1 / 4))) (listenerOf (likB (1 / 4)))))
    s = post s

/-! ### The same facts as theorems -/

example : probDistinct (prior : SignSystem → ℚ) = 1 / 2 := probDistinct_prior

example : probDistinct (posterior prior (likA (1 / 4 : ℚ))) = 4 / 7 :=
  probDistinct_single_quarter

example : probDistinct post = 16 / 25 := probDistinct_joint_quarter

example : IsPMF post := isPMF_jointPosterior' (by norm_num) (by norm_num)

example :
    IsStationary post
      (exchangeKernel (speakerOf prior (likA (1 / 4))) (listenerOf (likB (1 / 4)))) :=
  exchangeKernel_isStationary prior_pos (likA_pos (by norm_num) (by norm_num))
    (likB_pos (by norm_num) (by norm_num))

end SymbolEmergence.Examples
