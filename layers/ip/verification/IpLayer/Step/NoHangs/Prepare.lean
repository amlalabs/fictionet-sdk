import IpLayer.Step.Expire
import IpLayer.Step.Prepare
import IpLayer.Effect.Ip.Wake

/-! # What `prepare` does to IP's no-hangs measures

From `prepare`'s post (`PreparePost`) at a call before `U64.max / 2`, with
`eff` the later of the call's clock and IP's:

* `burst_le`, `rank_le`: `ipBurst` and `ipRank` do not rise;
* `deferredNow_iff`: the deferral is at the call's clock after `prepare` iff
  before (the deferral is kept, and IP's clock moves at most to `eff`);
* `len_zero`: answering nothing while not deferred, nothing is owed;
* `wake_gt`: answering nothing, the wake is after the call (the wake-up
  asked for, the reassemblies' and the deferral's are after `eff`, or at
  the clock's end, `U64.max - 1`);
* `rank_lt_of_due`: a due IP whose `prepare` answers nothing lowers
  `ipRank`: the message owed is dropped, a reassembly ends, or the wake-up
  asked for is cleared. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReassemble
open IpLayerSend IpLayerV4 IpLayerV6 IpLayerExpire IpEffect
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerNoHangs

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
  {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
  {s s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q q' : Whole.State} {now : U64}
  {o : Option (fictionet_core.layer.Header (fictionet_interface_packets.Frame U32))}
  {ag : List Whole.Ev} {ds : List StackBoundary.Frame} {es : List Whole.Ev}

theorem _root_.IpLayerExpire.PreparePost.burst_le (P : PreparePost mem c e4 e6 g4 g6 s q now o s' q' ag ds es) :
    ipBurst mem s' ≤ ipBurst mem s := by
  have := P.active_eq; have := P.owed_len_le; unfold ipBurst; omega

theorem _root_.IpLayerExpire.PreparePost.id_weight_le
    (P : PreparePost mem c e4 e6 g4 g6 s q now o s' q' ag ds es) :
    identificationWeight s'.host.ident4_wake ≤ identificationWeight s.host.ident4_wake := by
  rw [P.ident4_wake_eq]
  split
  · exact Nat.zero_le _
  · exact le_rfl

theorem _root_.IpLayerExpire.PreparePost.id_weight_lt
    (P : PreparePost mem c e4 e6 g4 g6 s q now o s' q' ag ds es)
    (due : identificationDue s.host (Machines.callNow now)) :
    identificationWeight s'.host.ident4_wake < identificationWeight s.host.ident4_wake := by
  rw [P.ident4_wake_eq, ite_eq_left due]
  simp [identificationWeight, due.1]

/-- Every deadline retained by prepare lies after the effective clock.
The public clock caps a saturated deadline at the final callable instant. -/
theorem _root_.IpLayerExpire.PreparePost.id_wake_gt
    (P : PreparePost mem c e4 e6 g4 g6 s q now o s' q' ag ds es)
    {t : Nat} (early : t < U64.max - 1)
    (le : t ≤ max (min now.val (U64.max - 1)) s.host.now.val) :
    t < identificationWake s'.host.ident4_wake := by
  unfold identificationWake
  rw [P.ident4_wake_eq]
  unfold identificationDue
  rw [Machines.callNow_val]
  have zero : (0#u64 : U64).val = 0 := rfl
  split_ifs <;> omega

theorem _root_.IpLayerExpire.PreparePost.rank_le (P : PreparePost mem c e4 e6 g4 g6 s q now o s' q' ag ds es) :
    ipRank mem s' ≤ ipRank mem s := by
  have := P.active_eq; have := P.owed_len_le; have := P.want_weight; have := P.id_weight_le; unfold ipRank; omega

/-- IP's clock after `prepare` is between its clock before and `eff`. -/
theorem _root_.IpLayerExpire.PreparePost.now_between (P : PreparePost mem c e4 e6 g4 g6 s q now o s' q' ag ds es) :
    s.host.now.val ≤ s'.host.now.val ∧
      s'.host.now.val ≤ max (min now.val (U64.max - 1)) s.host.now.val := by
  by_cases hde : ag = [] ∧ ds = [] ∧ es = []
  · rw [P.now_idle hde.1 hde.2.1 hde.2.2]; omega
  · have hm : ag ≠ [] ∨ ds ≠ [] ∨ es ≠ [] := by
      by_cases h0 : ag = []
      · by_cases h1 : ds = []
        · exact Or.inr (Or.inr (fun h2 => hde ⟨h0, h1, h2⟩))
        · exact Or.inr (Or.inl h1)
      · exact Or.inl h0
    rw [P.now_moved hm]; omega

theorem _root_.IpLayerExpire.PreparePost.deferredNow_iff (P : PreparePost mem c e4 e6 g4 g6 s q now o s' q' ag ds es) :
    IpLayerExpire.DeferredNow s' now ↔ IpLayerExpire.DeferredNow s now := by
  obtain ⟨h1, h2⟩ := P.now_between
  unfold IpLayerExpire.DeferredNow
  rw [P.deferred_eq, Machines.callNow_val]
  omega

theorem _root_.IpLayerExpire.PreparePost.len_zero (P : PreparePost mem c e4 e6 g4 g6 s q now o s' q' ag ds es)
    (hnone : o = none) (hnd : ¬ IpLayerExpire.DeferredNow s' now) : s'.host.icmp.len.val = 0 := by
  have := P.inv.owed.frames_len
  rw [P.none_owed_nil hnone hnd] at this
  simpa using this.symm

/-- **Answering nothing, `prepare` leaves a wake after the call.** -/
theorem _root_.IpLayerExpire.PreparePost.wake_gt (P : PreparePost mem c e4 e6 g4 g6 s q now o s' q' ag ds es)
    (hnone : o = none) {w : U64}
    (hw : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake mem s' = ok w)
    (early : now.val < U64.max / 2) : now.val < w.val := by
  obtain ⟨w', hw', run⟩ := ip_wake_effect mem s'
  rw [hw, ok.injEq] at hw'
  subst hw'
  have hbelow := P.inv.nowBelowMax
  obtain ⟨hb1, hb2⟩ := P.now_between
  have hwant : now.val < s'.host.want_wake.val := by
    by_cases hlt : max (min now.val (U64.max - 1)) s.host.now.val < U64.max - 1
    · have := P.want_gt hlt; omega
    · have := P.want_late (by omega); omega
  have hearl : now.val < s'.reasm.earliest.val := by
    by_cases hlt : max (min now.val (U64.max - 1)) s.host.now.val < U64.max - 1
    · have := P.earliest_gt hlt; omega
    · have := P.earliest_late (by omega); omega
  have hid := P.id_wake_gt (t := now.val) (by omega) (by omega)
  by_cases hlen : s'.host.icmp.len.val = 0
  · rw [run.quiet hlen]; omega
  · have hdn : IpLayerExpire.DeferredNow s' now := by
      by_contra hnd; exact hlen (P.len_zero hnone hnd)
    have hdnv : s'.deferred_at.val = max (min now.val (U64.max - 1)) s'.host.now.val := by
      have := hdn; unfold IpLayerExpire.DeferredNow at this; rwa [Machines.callNow_val] at this
    have hlive : DeferredLive s' := ⟨by omega, by omega⟩
    rw [run.deferred hlen hlive]
    unfold deferredNext
    split_ifs <;> omega

/-- **A due IP whose `prepare` answers nothing lowers `ipRank`.** -/
theorem _root_.IpLayerExpire.PreparePost.rank_lt_of_due (P : PreparePost mem c e4 e6 g4 g6 s q now o s' q' ag ds es)
    (hnone : o = none) {w : U64}
    (hw : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake mem s = ok w)
    (hdue : w.val ≤ now.val) (early : now.val < U64.max / 2) :
    ipRank mem s' < ipRank mem s := by
  obtain ⟨w', hw', run⟩ := ip_wake_effect mem s
  rw [hw, ok.injEq] at hw'
  subst hw'
  have hmax64 : core.num.U64.MAX.val = U64.max := by
    simp [core.num.U64.MAX, U64.max, U64.numBits]; rfl
  have h2max : 4 ≤ U64.max := by simp [U64.max, U64.numBits]
  have hbelow := P.inv.nowBelowMax
  obtain ⟨hb1, hb2⟩ := P.now_between
  have hact := P.active_eq
  have hlen := P.owed_len_le
  have hwt := P.want_weight
  have hid := P.id_weight_le
  by_cases due : identificationWake s.host.ident4_wake ≤ now.val
  · have real : identificationDue s.host (Machines.callNow now) := by
      unfold identificationDue
      rw [Machines.callNow_val]
      unfold identificationWake at due
      split_ifs at due <;> omega
    have := P.id_weight_lt real
    unfold ipRank
    omega
  -- what lowers the rank: nothing owed left, a reassembly ended, or the wake-up cleared
  have owed_drop : s.host.icmp.len.val ≠ 0 → ¬ IpLayerExpire.DeferredNow s' now →
      ipRank mem s' < ipRank mem s := by
    intro hl hnd
    have := P.len_zero hnone hnd
    unfold ipRank; omega
  have reasm_drop : s.reasm.earliest.val ≤ now.val → ipRank mem s' < ipRank mem s := by
    intro he
    have := P.progress (by omega) (by omega) (Or.inl (by omega))
    unfold ipRank; omega
  have want_drop : s.host.want_wake.val ≤ now.val → ipRank mem s' < ipRank mem s := by
    intro hwle
    have hww : wantWeight s'.host.want_wake < wantWeight s.host.want_wake := by
      by_cases hz : s.host.want_wake = 0#u64
      · have hne := P.want_ne_zero
        unfold wantWeight
        simp only [hz, ↓reduceIte, hne]
        split_ifs <;> omega
      · have hnm : s.host.want_wake ≠ core.num.U64.MAX := by
          intro h; rw [h, hmax64] at hwle; omega
        have hclr := P.want_clear hz hnm (by omega)
        unfold wantWeight
        simp only [hz, hnm, hclr, ↓reduceIte]
        decide
    unfold ipRank; omega
  by_cases hl : s.host.icmp.len.val = 0
  · have := run.quiet hl
    by_cases he : s.reasm.earliest.val ≤ now.val
    · exact reasm_drop he
    · exact want_drop (by omega)
  · by_cases hlive : DeferredLive s
    · have := run.deferred hl hlive
      by_cases he : s.reasm.earliest.val ≤ now.val
      · exact reasm_drop he
      · by_cases hwle : s.host.want_wake.val ≤ now.val
        · exact want_drop hwle
        · -- the deferral is before the call: not at its clock any more
          apply owed_drop hl
          intro hdn
          rw [P.deferredNow_iff] at hdn
          unfold IpLayerExpire.DeferredNow at hdn
          rw [Machines.callNow_val] at hdn
          unfold deferredNext at this
          split_ifs at this <;> omega
    · apply owed_drop hl
      intro hdn
      rw [P.deferredNow_iff] at hdn
      unfold IpLayerExpire.DeferredNow at hdn
      rw [Machines.callNow_val] at hdn
      exact hlive ⟨by omega, by omega⟩

end IpLayerNoHangs
