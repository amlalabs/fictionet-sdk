import StackProofs.Top.Glue.PollNetTraceReceiveLimitTimersBase
import FictionetLayerLink

/-! # Which Neighbor Discovery frame is ready: no read of the receive limit

See `PollNetTraceReceiveLimitTimersBase.lean`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link LinkMarkFree

set_option autoImplicit false

namespace StackGlue.Poll.ReceiveLimit

/-- `discovery.Link.ready_dad` on the link: it reads no receive limit. -/
def readyDadN {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (self : Link M A N O N6 R6 D6 Ow OU) (now : U64) : Result Usize :=
  discovery.Link.ready_dad mem self now

/-- `discovery.Link.ready_dad` reads no receive limit. -/
theorem readyDad_limit {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (f0 : Medium) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f25 : When) (f26 : When) (f27 : When) (d : Usize) (now : U64) :
    discovery.Link.ready_dad mem (Link.mk f0 d f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now = readyDadN mem (Link.mk f0 0#usize f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now := by
  unfold readyDadN
  limit_free [discovery.Link.ready_dad]

/-- `discovery.Link.ready_ns_loop` with the receive limit zero in its arguments. -/
def readyNsLoopN {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (y0 : Medium) (y2 : U32) (y3 : Array U8 6#usize) (y4 : A) (y5 : Usize) (y6 : A) (y7 : Usize) (y8 : Usize) (y9 : N) (y10 : Usize) (y11 : NeighbourHint) (y12 : U64) (y13 : U64) (y14 : U64) (y15 : O) (y16 : Usize) (y17 : N6) (y18 : R6) (y19 : U64) (y20 : U64) (y21 : U64) (y22 : U8) (y23 : U32) (y24 : U8) (y25 : U8) (y26 : U64) (y27 : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20) (y28 : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20) (y29 : U64) (y30 : U128) (y31 : Usize) (y32 : D6) (y33 : nd.Enabled) (y34 : U64) (y35 : U64) (y36 : When) (y37 : unheld.Unheld) (y38 : Usize) (y39 : Ow) (y40 : Usize) (y41 : Usize) (y42 : OU) (y43 : Usize) (y44 : Usize) (y45 : Usize) (y46 : U64) (y47 : U64) (y48 : U64) (y49 : When) (y50 : When) (y51 : When) (y52 : U64) (y53 : Usize) (y54 : Slice nd.Neighbour6) (y55 : Usize) : Result Usize :=
  discovery.Link.ready_ns_loop mem y0 0#usize y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 y32 y33 y34 y35 y36 y37 y38 y39 y40 y41 y42 y43 y44 y45 y46 y47 y48 y49 y50 y51 y52 y53 y54 y55

theorem readyNsLoop_limit_meas {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (y52 : U64) (y53 : Usize) (y54 : Slice nd.Neighbour6) :
    ∀ (k : Nat) (y55 : Usize) (y0 : Medium) (y1 : Usize) (y2 : U32) (y3 : Array U8 6#usize) (y4 : A) (y5 : Usize) (y6 : A) (y7 : Usize) (y8 : Usize) (y9 : N) (y10 : Usize) (y11 : NeighbourHint) (y12 : U64) (y13 : U64) (y14 : U64) (y15 : O) (y16 : Usize) (y17 : N6) (y18 : R6) (y19 : U64) (y20 : U64) (y21 : U64) (y22 : U8) (y23 : U32) (y24 : U8) (y25 : U8) (y26 : U64) (y27 : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20) (y28 : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20) (y29 : U64) (y30 : U128) (y31 : Usize) (y32 : D6) (y33 : nd.Enabled) (y34 : U64) (y35 : U64) (y36 : When) (y37 : unheld.Unheld) (y38 : Usize) (y39 : Ow) (y40 : Usize) (y41 : Usize) (y42 : OU) (y43 : Usize) (y44 : Usize) (y45 : Usize) (y46 : U64) (y47 : U64) (y48 : U64) (y49 : When) (y50 : When) (y51 : When), Usize.max - y55.val ≤ k →
      discovery.Link.ready_ns_loop mem y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 y32 y33 y34 y35 y36 y37 y38 y39 y40 y41 y42 y43 y44 y45 y46 y47 y48 y49 y50 y51 y52 y53 y54 y55 = readyNsLoopN mem y0 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 y32 y33 y34 y35 y36 y37 y38 y39 y40 y41 y42 y43 y44 y45 y46 y47 y48 y49 y50 y51 y52 y53 y54 y55 := by
  intro k
  induction k with
  | zero =>
    intro y55 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 y32 y33 y34 y35 y36 y37 y38 y39 y40 y41 y42 y43 y44 y45 y46 y47 y48 y49 y50 y51 hm
    conv_lhs => rw [discovery.Link.ready_ns_loop]
    conv_rhs => rw [readyNsLoopN, discovery.Link.ready_ns_loop]
    have hno : ∀ i : Usize, ¬ (y55 < i) := fun i hi => by scalar_tac
    limit_free [discovery.Link.ns_ready, hno]
  | succ k ih =>
    intro y55 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 y32 y33 y34 y35 y36 y37 y38 y39 y40 y41 y42 y43 y44 y45 y46 y47 y48 y49 y50 y51 hm
    conv_lhs => rw [discovery.Link.ready_ns_loop]
    conv_rhs => rw [readyNsLoopN, discovery.Link.ready_ns_loop]
    by_cases hlt : y55.val < Usize.max
    · obtain ⟨next, step, after⟩ := Library.ok_of_spec (Usize.add_spec (x := y55) (y := 1#usize) (by scalar_tac))
      have rest : ∀ (y0 : Medium) (y1 : Usize) (y2 : U32) (y3 : Array U8 6#usize) (y4 : A) (y5 : Usize) (y6 : A) (y7 : Usize) (y8 : Usize) (y9 : N) (y10 : Usize) (y11 : NeighbourHint) (y12 : U64) (y13 : U64) (y14 : U64) (y15 : O) (y16 : Usize) (y17 : N6) (y18 : R6) (y19 : U64) (y20 : U64) (y21 : U64) (y22 : U8) (y23 : U32) (y24 : U8) (y25 : U8) (y26 : U64) (y27 : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20) (y28 : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20) (y29 : U64) (y30 : U128) (y31 : Usize) (y32 : D6) (y33 : nd.Enabled) (y34 : U64) (y35 : U64) (y36 : When) (y37 : unheld.Unheld) (y38 : Usize) (y39 : Ow) (y40 : Usize) (y41 : Usize) (y42 : OU) (y43 : Usize) (y44 : Usize) (y45 : Usize) (y46 : U64) (y47 : U64) (y48 : U64) (y49 : When) (y50 : When) (y51 : When), discovery.Link.ready_ns_loop mem y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 y32 y33 y34 y35 y36 y37 y38 y39 y40 y41 y42 y43 y44 y45 y46 y47 y48 y49 y50 y51 y52 y53 y54 next = readyNsLoopN mem y0 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 y32 y33 y34 y35 y36 y37 y38 y39 y40 y41 y42 y43 y44 y45 y46 y47 y48 y49 y50 y51 y52 y53 y54 next :=
        fun y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 y32 y33 y34 y35 y36 y37 y38 y39 y40 y41 y42 y43 y44 y45 y46 y47 y48 y49 y50 y51 => ih next y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 y32 y33 y34 y35 y36 y37 y38 y39 y40 y41 y42 y43 y44 y45 y46 y47 y48 y49 y50 y51 (by scalar_tac)
      limit_free [discovery.Link.ns_ready, step, rest]
    · have hno : ∀ i : Usize, ¬ (y55 < i) := fun i hi => hlt (by scalar_tac)
      limit_free [discovery.Link.ns_ready, hno]

/-- `discovery.Link.ready_ns_loop` reads no receive limit. -/
theorem readyNsLoop_limit {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (y0 : Medium) (y1 : Usize) (y2 : U32) (y3 : Array U8 6#usize) (y4 : A) (y5 : Usize) (y6 : A) (y7 : Usize) (y8 : Usize) (y9 : N) (y10 : Usize) (y11 : NeighbourHint) (y12 : U64) (y13 : U64) (y14 : U64) (y15 : O) (y16 : Usize) (y17 : N6) (y18 : R6) (y19 : U64) (y20 : U64) (y21 : U64) (y22 : U8) (y23 : U32) (y24 : U8) (y25 : U8) (y26 : U64) (y27 : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20) (y28 : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20) (y29 : U64) (y30 : U128) (y31 : Usize) (y32 : D6) (y33 : nd.Enabled) (y34 : U64) (y35 : U64) (y36 : When) (y37 : unheld.Unheld) (y38 : Usize) (y39 : Ow) (y40 : Usize) (y41 : Usize) (y42 : OU) (y43 : Usize) (y44 : Usize) (y45 : Usize) (y46 : U64) (y47 : U64) (y48 : U64) (y49 : When) (y50 : When) (y51 : When) (y52 : U64) (y53 : Usize) (y54 : Slice nd.Neighbour6) (y55 : Usize) :
    discovery.Link.ready_ns_loop mem y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 y32 y33 y34 y35 y36 y37 y38 y39 y40 y41 y42 y43 y44 y45 y46 y47 y48 y49 y50 y51 y52 y53 y54 y55 = readyNsLoopN mem y0 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 y32 y33 y34 y35 y36 y37 y38 y39 y40 y41 y42 y43 y44 y45 y46 y47 y48 y49 y50 y51 y52 y53 y54 y55 := by
  exact readyNsLoop_limit_meas mem y52 y53 y54 _ y55 y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 y32 y33 y34 y35 y36 y37 y38 y39 y40 y41 y42 y43 y44 y45 y46 y47 y48 y49 y50 y51 (le_refl _)

/-- `discovery.Link.ready_ns` on the link: it reads no receive limit. -/
def readyNsN {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (self : Link M A N O N6 R6 D6 Ow OU) (now : U64) : Result Usize :=
  discovery.Link.ready_ns mem self now

/-- `discovery.Link.ready_ns` reads no receive limit. -/
theorem readyNs_limit {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (f0 : Medium) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f25 : When) (f26 : When) (f27 : When) (d : Usize) (now : U64) :
    discovery.Link.ready_ns mem (Link.mk f0 d f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now = readyNsN mem (Link.mk f0 0#usize f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now := by
  unfold readyNsN
  limit_free [discovery.Link.ready_ns, readyNsLoop_limit]

/-- `discovery.Link.ready_rs` on the link: it reads no receive limit. -/
def readyRsN {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (self : Link M A N O N6 R6 D6 Ow OU) (now : U64) : Result Bool :=
  discovery.Link.ready_rs mem self now

/-- `discovery.Link.ready_rs` reads no receive limit. -/
theorem readyRs_limit {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (f0 : Medium) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f25 : When) (f26 : When) (f27 : When) (d : Usize) (now : U64) :
    discovery.Link.ready_rs mem (Link.mk f0 d f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now = readyRsN mem (Link.mk f0 0#usize f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now := by
  unfold readyRsN
  limit_free [discovery.Link.ready_rs]

/-- `discovery.Link.nd_ready_len` on the link: it reads no receive limit. -/
def ndReadyLenN {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (self : Link M A N O N6 R6 D6 Ow OU) (now : U64) : Result Usize :=
  discovery.Link.nd_ready_len mem self now

/-- `discovery.Link.nd_ready_len` reads no receive limit. -/
theorem ndReadyLen_limit {M A N O N6 R6 D6 Ow OU : Type} (mem : memory.Memory M A N O N6 R6 D6 Ow OU) (f0 : Medium) (f2 : U32) (f3 : Array U8 6#usize) (f4 : A) (f5 : Usize) (f6 : A) (f7 : Usize) (f8 : Usize) (f9 : N) (f10 : Usize) (f11 : NeighbourHint) (f12 : U64) (f13 : U64) (resolutionSerial : U64) (f14 : nd.Nd M A N O N6 R6 D6 Ow OU) (f15 : Ow) (f16 : Usize) (f17 : Usize) (f18 : OU) (f19 : Usize) (f20 : Usize) (f21 : Usize) (f22 : U64) (f23 : U64) (f24 : U64) (f25 : When) (f26 : When) (f27 : When) (d : Usize) (now : U64) :
    discovery.Link.nd_ready_len mem (Link.mk f0 d f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now = ndReadyLenN mem (Link.mk f0 0#usize f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 resolutionSerial f14 f15 f16 f17 f18 f19 f20 f21 f22 f23 f24 f25 f26 f27) now := by
  unfold ndReadyLenN
  limit_free [discovery.Link.nd_ready_len, readyDad_limit, readyNs_limit, readyRs_limit]

end StackGlue.Poll.ReceiveLimit
