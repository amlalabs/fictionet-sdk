import IpLayer.Step.Expire
import IpLayer.Step.Prepare
import IpLayer.Effect.Ip.Wake

/-! # What `prepare` does to IP's no-hangs measures

From `prepare`'s post (`PreparePost`) at a call before `U64.max / 2`, with
`eff` the later of the call's clock and IP's:

* `burst_le`, `rank_le`: `ipBurst` and `ipRank` do not rise;
* `deferredNow_iff`: after an empty answer, a deferral at the call's clock
  or a retained retry is unchanged;
* `len_zero`: answering nothing while not deferred, nothing is owed;
* `wake_gt`: after an empty answer, the egress wake is after the call once
  any upward configuration notice has been drained;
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

theorem _root_.IpLayerExpire.PreparePost.deferredNow_iff
    (P : PreparePost mem c e4 e6 g4 g6 s q now o s' q' ag ds es) (hnone : o = none) :
    DeferredNow s' now ↔ DeferredNow s now := by
  obtain ⟨h1, h2⟩ := P.now_between
  have clock : max (Machines.callNow now).val s'.host.now.val =
      max (Machines.callNow now).val s.host.now.val := by
    rw [Machines.callNow_val]
    omega
  unfold DeferredNow
  rcases P.deferral with ⟨mark, retry⟩ | ⟨_, _, _, offered⟩
  · rw [mark, retry, clock]
  · exact (offered hnone).elim

theorem _root_.IpLayerExpire.PreparePost.len_zero (P : PreparePost mem c e4 e6 g4 g6 s q now o s' q' ag ds es)
    (hnone : o = none) (hnd : ¬ IpLayerExpire.DeferredNow s' now) : s'.host.icmp.len.val = 0 := by
  have := P.inv.owed.frames_len
  rw [P.none_owed_nil hnone hnd] at this
  simpa using this.symm

private theorem retryAt_after
    (st : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (mark : U64) (retry : fictionet_core.layer.Retry)
    (pending : RetryPending st now retry) (early : now.val < U64.max - 1) :
    now.val < (wakeRetryAt mark (some retry)).val := by
  cases retry with
  | At at_ =>
    change now.val < at_.val
    simp only [RetryPending, Machines.callNow_val] at pending
    omega
  | OnLowerProgress =>
    change now.val < core.num.U64.MAX.val
    rw [show core.num.U64.MAX.val = U64.max by simp [core.num.U64.MAX, U64.max_eq, U64.rMax]]
    omega

theorem _root_.IpLayerExpire.PreparePost.wake_gt (P : PreparePost mem c e4 e6 g4 g6 s q now o s' q' ag ds es)
    (hnone : o = none) {w : U64}
    (hw : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake mem s' = ok w)
    (early : now.val < U64.max / 2) : now.val < w.val := by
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
  · obtain ⟨w', run, value⟩ := ip_wake_quiet mem s' ⟨P.inv.routes4Empty, P.inv.routes6Empty⟩ hlen
    rw [hw, Result.ok.injEq] at run
    subst w'
    omega
  · have blocked : DeferredNow s' now := by
      by_contra hnd
      exact hlen (P.len_zero hnone hnd)
    cases held : s'.retry with
    | none =>
      have mark : s'.deferred_at.val = max (min now.val (U64.max - 1)) s'.host.now.val := by
        rcases blocked with retained | mark
        · exact (retained held).elim
        · simpa only [Machines.callNow_val] using mark
      obtain ⟨w', run, effect⟩ := ip_wake_effect mem s' (Or.inl ⟨P.inv.routes4Empty, P.inv.routes6Empty⟩)
        (let ⟨o, read, _⟩ := front_spec mem s'.host.icmp q'.owed P.inv.owed; ⟨o, read⟩)
      rw [hw, Result.ok.injEq] at run
      subst w'
      have live : DeferredLive s' := ⟨by omega, by omega⟩
      rw [effect.deferred hlen held live, routeEnd_none mem ⟨P.inv.routes4Empty, P.inv.routes6Empty⟩]
      unfold deferredNext
      split_ifs <;> omega
    | some entry =>
      obtain ⟨hop, retry⟩ := entry
      have notEmpty : q'.owed ≠ [] := by
        intro empty
        have size := P.inv.owed.frames_len
        rw [empty] at size
        exact hlen size.symm
      obtain ⟨front, readable, _, describes⟩ := front_spec mem s'.host.icmp q'.owed P.inv.owed
      obtain ⟨f, rest, owed⟩ := List.exists_cons_of_ne_nil notEmpty
      obtain ⟨unit, answer, _⟩ := describes f rest owed
      rw [answer] at readable
      obtain ⟨same, pending⟩ := P.retry_wait unit hop retry readable held
      have beforeRetry := retryAt_after s' s'.deferred_at retry pending (by omega)
      rw [ip_wake_exact mem s' ⟨P.inv.routes4Empty, P.inv.routes6Empty⟩] at hw
      unfold ipWake at hw
      have queue : s'.host.icmp.len ≠ 0#usize := fun eq => hlen (congrArg UScalar.val eq)
      simp only [queue, ↓reduceIte, held, readable, bind_ok,
        IpLayerDropTo.same_hop_spec, same, decide_true] at hw
      rw [wake_at_value mem s' _ _ hw]
      omega

/-- **A due IP whose `prepare` answers nothing lowers `ipRank`.** -/
theorem _root_.IpLayerExpire.PreparePost.rank_lt_of_due (P : PreparePost mem c e4 e6 g4 g6 s q now o s' q' ag ds es)
    (noRoutes : NoRoutes s.host) (hnone : o = none) {w : U64}
    (hw : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wake mem s = ok w)
    (hdue : w.val ≤ now.val) (early : now.val < U64.max / 2) :
    ipRank mem s' < ipRank mem s := by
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
  by_cases reasmDue : s.reasm.earliest.val ≤ now.val
  · exact reasm_drop reasmDue
  by_cases wantDue : s.host.want_wake.val ≤ now.val
  · exact want_drop wantDue
  by_contra! noProgress
  unfold ipRank at noProgress
  have drops : ds = [] := List.eq_nil_of_length_eq_zero (by omega)
  have expiries : es = [] := List.eq_nil_of_length_eq_zero (by omega)
  have kept := P.owed_kept drops expiries
  by_cases quiet : s.host.icmp.len.val = 0
  · obtain ⟨w', run, value⟩ := ip_wake_quiet mem s noRoutes quiet
    rw [hw, Result.ok.injEq] at run
    subst w'
    omega
  have qnotEmpty : q.owed ≠ [] := by
    intro empty
    have size := P.owed_before.frames_len
    rw [empty] at size
    exact quiet size.symm
  have ⟨f, past, head⟩ := List.exists_cons_of_ne_nil qnotEmpty
  have head' : q'.owed = f :: past := kept.trans head
  have produced : s'.host.icmp.len.val ≠ 0 := by
    have size := P.inv.owed.frames_len
    rw [head'] at size
    simp only [List.length_cons] at size
    omega
  have deferred : DeferredNow s' now := by
    by_contra unblocked
    exact produced (P.len_zero hnone unblocked)
  cases held : s.retry with
  | none =>
    have atClock := (P.deferredNow_iff hnone).mp deferred
    have mark : s.deferred_at.val = max (min now.val (U64.max - 1)) s.host.now.val := by
      rcases atClock with retained | time
      · exact (retained held).elim
      · simpa only [Machines.callNow_val] using time
    obtain ⟨w', run, effect⟩ := ip_wake_effect mem s (Or.inl noRoutes)
      (let ⟨o, read, _⟩ := front_spec mem s.host.icmp q.owed P.owed_before; ⟨o, read⟩)
    rw [hw, Result.ok.injEq] at run
    subst w'
    have live : DeferredLive s := ⟨by omega, by omega⟩
    rw [effect.deferred quiet held live, routeEnd_none mem noRoutes] at hdue
    unfold deferredNext at hdue
    split_ifs at hdue <;> omega
  | some entry =>
    obtain ⟨hop, retry⟩ := entry
    have retained : s'.retry = some (hop, retry) := by
      rcases P.deferral with ⟨_, stored⟩ | ⟨_, _, _, offered⟩
      · exact stored.trans held
      · exact (offered hnone).elim
    obtain ⟨front, read, _, describes⟩ := front_spec mem s.host.icmp q.owed P.owed_before
    obtain ⟨unit, answer, _, _, hopBefore, _⟩ := describes f past head
    rw [answer] at read
    obtain ⟨front', read', _, describes'⟩ := front_spec mem s'.host.icmp q'.owed P.inv.owed
    obtain ⟨unit', answer', _, _, hopAfter, _⟩ := describes' f past head'
    rw [answer'] at read'
    obtain ⟨matched, pending⟩ := P.retry_wait unit' hop retry read' retained
    have same : addrOf hop = addrOf unit.requested.next_hop :=
      matched.trans (hopAfter.trans hopBefore.symm)
    have retryAfter := retryAt_after s' s.deferred_at retry pending (by omega)
    have queue : s.host.icmp.len ≠ 0#usize := fun eq => quiet (congrArg UScalar.val eq)
    rw [ip_wake_exact mem s noRoutes] at hw
    unfold ipWake at hw
    simp only [queue, ↓reduceIte, held, read, bind_ok,
      IpLayerDropTo.same_hop_spec, same, decide_true] at hw
    rw [wake_at_value mem s _ _ hw] at hdue
    omega

end IpLayerNoHangs
