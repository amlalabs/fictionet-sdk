import StackProofs.Top.Glue.PollEgressNetworkQuiet
import IpLayer.Step.Prepare
import IpLayer.Top.LaterClock

/-! Independent stage-wise fixed-point leaves for native `Ip.prepare`
returning `none`:

1. Stage 1 (`want_wake`), Stage 2 (`Host.set_now`, covering arbitrary installed
   static routes), Stage 3 (`ident4_wake`), and Stage 4 (`Host.path_mtu_clock`).
2. Stage 5 (`icmp.Icmp.front_fitting` and `Host.settle_owed`): unconditional
   idempotence on its own output, plus `IpHeadFitsAt`.
3. Stage 7 (`IpPrepareQuietHead`): unconditional extraction for empty,
   deferred-at-`eff`, and retry-waiting ICMP heads. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

private theorem callNow_idemp (tick : U64) :
    Machines.callNow (Machines.callNow tick) = Machines.callNow tick := by
  apply UScalar.eq_of_val_eq
  simp only [Machines.callNow_val, min_assoc, min_self]

private theorem callNow_lt_u64_max (tick : U64) : (Machines.callNow tick).val < U64.max := by
  rw [Machines.callNow_val]
  have hPos : 0 < U64.max := by rw [U64.max_eq]; omega
  omega

/-! ## Section 1: Stage 1–4 leaves -/

section Stages1To4

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

/-- Stage 1 (`want_wake`) yields a wake that is either `U64.MAX` or strictly
above every clock `n ≤ max (callNow tick) hnow`, provided `want_wake = 0` is not
evaluated at the clock ceiling `U64.max - 1`. -/
theorem prepare_want_wake_fixed
    {ww tick hnow ww1 : U64}
    (hBound : ww = 0#u64 → max (Machines.callNow tick).val hnow.val < U64.max - 1)
    (hRun :
      (if ww != core.num.U64.MAX then do
        let eff ← if Machines.callNow tick > hnow then ok (Machines.callNow tick) else ok hnow
        if ww = 0#u64 then do
          let i1 ← core.num.U64.MAX - 1#u64
          if eff < i1 then eff + 1#u64 else ok i1
        else if ww <= eff then ok core.num.U64.MAX else ok ww
      else ok ww) = ok ww1) :
    ww1 = core.num.U64.MAX ∨
      (Machines.callNow tick < ww1 ∧
        ∀ n : U64, n.val ≤ max (Machines.callNow tick).val hnow.val → n < ww1) := by
  obtain ⟨ww', P⟩ := IpLayerExpire.prepare_want_wake_spec ww (Machines.callNow tick) hnow
  cases Library.ok_inj (P.run.symm.trans hRun)
  by_cases hMax : ww1 = core.num.U64.MAX
  · exact Or.inl hMax
  · right
    have hGt : max (Machines.callNow tick).val hnow.val < ww1.val := by
      by_cases hz : ww = 0#u64
      · exact P.after_now (hBound hz)
      · by_cases hwMax : ww = core.num.U64.MAX
        · have hR := P.run
          simp only [hwMax, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hR
          exact (hMax hR.symm).elim
        · by_cases hLe : ww.val ≤ max (Machines.callNow tick).val hnow.val
          · exact (hMax (P.passed hz hwMax hLe)).elim
          · have hR := P.run
            have hNe : (ww != core.num.U64.MAX) = true := by simp [hwMax]
            have hEff : (if Machines.callNow tick > hnow then ok (Machines.callNow tick) else ok hnow :
                Result U64) = ok (if Machines.callNow tick > hnow then Machines.callNow tick else hnow) := by
              split_ifs <;> rfl
            have hEffVal : (if Machines.callNow tick > hnow then Machines.callNow tick else hnow).val =
                max (Machines.callNow tick).val hnow.val := by split_ifs <;> scalar_tac
            have hNotLe : ¬ ww ≤ (if Machines.callNow tick > hnow then Machines.callNow tick else hnow) := by
              intro h; have : ww.val ≤ (if Machines.callNow tick > hnow then Machines.callNow tick else hnow).val := h
              omega
            rw [ite_eq_left hNe, hEff, bind_ok, ite_eq_right hz, ite_eq_right hNotLe, ok.injEq] at hR
            subst hR; omega
    exact ⟨show (Machines.callNow tick).val < ww1.val by omega,
      fun n hn => show n.val < ww1.val by omega⟩

/-- If `h.now` is not before `callNow tick` and both route-cache expiries are strictly after
`callNow tick`, then `Host.set_now mem h (callNow tick)` leaves `h` unchanged. -/
theorem host_set_now_fixed_of_fields
    {h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {tick : U64}
    (hNow : (Machines.callNow tick).val ≤ h.now.val)
    (h4 : Machines.callNow tick < h.last4_until)
    (h6 : Machines.callNow tick < h.last6_until) :
    Host.set_now mem h (Machines.callNow tick) = ok h := by
  unfold Host.set_now
  rw [Machines.call_time_eq, callNow_idemp, bind_ok, IpLayerHost.later_clock_of_ge hNow, bind_ok]
  simp only [not_le_of_gt h4, not_le_of_gt h6, ↓reduceIte, bind_ok, uncurry_apply_pair]

/-- Stage 2 (`Host.set_now`, covering arbitrary installed static routes) keeps the later of
`h.now` and `callNow tick` and leaves strictly future route-cache expiries, so a second
same-tick `Host.set_now` is an exact fixed point. -/
theorem host_set_now_fixed
    {h h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {tick : U64}
    (hRun : Host.set_now mem h (Machines.callNow tick) = ok h') :
    h'.now.val = max h.now.val (Machines.callNow tick).val ∧
    Machines.callNow tick < h'.last4_until ∧
    Machines.callNow tick < h'.last6_until ∧
    h'.want_wake = h.want_wake ∧
    h'.ident4_wake = h.ident4_wake ∧
    h'.routes4_len = h.routes4_len ∧
    h'.routes6_len = h.routes6_len ∧
    h'.has_pmtu4 = h.has_pmtu4 ∧
    h'.has_pmtu6 = h.has_pmtu6 ∧
    h'.pmtu6 = h.pmtu6 ∧
    h'.path_mtu_entries = h.path_mtu_entries ∧
    h'.payload_max = h.payload_max ∧
    h'.config = h.config ∧
    h'.icmp = h.icmp ∧
    Host.set_now mem h' (Machines.callNow tick) = ok h' := by
  have hLtMax : Machines.callNow tick < core.num.U64.MAX := by
    show (Machines.callNow tick).val < core.num.U64.MAX.val
    rw [show core.num.U64.MAX.val = U64.max from by rw [U64.max_eq]; rfl]
    exact callNow_lt_u64_max tick
  unfold Host.set_now at hRun
  rw [Machines.call_time_eq, callNow_idemp, bind_ok] at hRun
  obtain ⟨clock, pick, hRun⟩ := Library.bind_ok_inv hRun
  have hClock := IpLayerHost.later_clock_val pick
  have hLater : (Machines.callNow tick).val ≤ clock.val := by omega
  by_cases h4 : Machines.callNow tick ≥ h.last4_until <;>
    by_cases h6 : Machines.callNow tick ≥ h.last6_until <;>
    (simp only [h4, h6, ↓reduceIte, bind_ok, uncurry_apply_pair, ok.injEq] at hRun
     subst hRun)
  · exact ⟨hClock, hLtMax, hLtMax, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      host_set_now_fixed_of_fields hLater hLtMax hLtMax⟩
  · have h6' : Machines.callNow tick < h.last6_until := Nat.lt_of_not_ge h6
    exact ⟨hClock, hLtMax, h6', rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      host_set_now_fixed_of_fields hLater hLtMax h6'⟩
  · have h4' : Machines.callNow tick < h.last4_until := Nat.lt_of_not_ge h4
    exact ⟨hClock, h4', hLtMax, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      host_set_now_fixed_of_fields hLater h4' hLtMax⟩
  · have h4' : Machines.callNow tick < h.last4_until := Nat.lt_of_not_ge h4
    have h6' : Machines.callNow tick < h.last6_until := Nat.lt_of_not_ge h6
    exact ⟨hClock, h4', h6', rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      host_set_now_fixed_of_fields hLater h4' h6'⟩

/-- Stage 3 (`ident4_wake`) leaves `ident4_wake` either `0` or strictly above
both `callNow tick` and `h'.now`, preserves `max (callNow tick) now`, and
touches only `now` and `ident4_wake`. -/
theorem prepare_ident4_fixed
    {h h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {tick : U64}
    (hRun :
      (do
        if h.ident4_wake != 0#u64 then
          if h.ident4_wake ≤ Machines.callNow tick then do
            let (_, next) ← Host.tick mem h (Machines.callNow tick)
            ok { next with ident4_wake := 0#u64 }
          else if h.ident4_wake ≤ h.now then do
            let (_, next) ← Host.tick mem h (Machines.callNow tick)
            ok { next with ident4_wake := 0#u64 }
          else ok h
        else ok h) = ok h') :
    h' = { h with now := h'.now, ident4_wake := h'.ident4_wake } ∧
    h.now.val ≤ h'.now.val ∧
    max (Machines.callNow tick).val h'.now.val = max (Machines.callNow tick).val h.now.val ∧
    (h'.ident4_wake = 0#u64 ∨
      (Machines.callNow tick < h'.ident4_wake ∧ h'.now < h'.ident4_wake)) := by
  obtain ⟨h1, hRun1, hDue, hIdle⟩ :=
    IpLayerExpire.prepare_identification_clock mem h (Machines.callNow tick) (callNow_lt_u64_max tick)
  cases Library.ok_inj (hRun1.symm.trans hRun)
  by_cases due : IpLayerExpire.identificationDue h (Machines.callNow tick)
  · obtain ⟨eff, hEff, hS⟩ := hDue due
    rw [hS]
    exact ⟨rfl, by rw [hEff]; exact Nat.le_max_right _ _,
      by change max (Machines.callNow tick).val eff.val = _; rw [hEff]; omega, Or.inl rfl⟩
  · rw [hIdle due]
    refine ⟨rfl, le_rfl, rfl, ?_⟩
    by_cases hz : h.ident4_wake = 0#u64
    · exact Or.inl hz
    · right
      have hNz : h.ident4_wake.val ≠ 0 := fun e => hz (UScalar.eq_of_val_eq e)
      have hGt : max (Machines.callNow tick).val h.now.val < h.ident4_wake.val := by
        by_contra hNot; exact due ⟨hNz, Nat.le_of_not_lt hNot⟩
      exact ⟨show (Machines.callNow tick).val < h.ident4_wake.val by omega,
        show h.now.val < h.ident4_wake.val by omega⟩

/-- If `has_pmtu4 || has_pmtu6 = true` implies `callNow tick ≤ h.now`, then
`Host.path_mtu_clock mem h (callNow tick)` leaves `h` unchanged. -/
theorem path_mtu_clock_fixed_of_clock
    {h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {tick : U64}
    (hClock : (h.has_pmtu4 = true ∨ h.has_pmtu6 = true) →
      (Machines.callNow tick).val ≤ h.now.val) :
    Host.path_mtu_clock mem h (Machines.callNow tick) = ok h := by
  rw [IpLayerPmtu.path_mtu_clock_eq]
  by_cases hOr : (h.has_pmtu4 || h.has_pmtu6) = true
  · simp only [hOr, ↓reduceIte]
    unfold Host.tick
    rw [Machines.call_time_eq, callNow_idemp, bind_ok]
    have hLe := hClock (Bool.or_eq_true _ _ |>.mp hOr)
    have hNotGt : ¬ (Machines.callNow tick > h.now) := by
      intro hGt; have : h.now.val < (Machines.callNow tick).val := hGt; omega
    simp only [hNotGt, ↓reduceIte, bind_ok, uncurry_apply_pair]
  · simp only [hOr, Bool.false_eq_true, ↓reduceIte]

/-- Stage 4 (`Host.path_mtu_clock`) advances `now` only to `max (callNow tick) now`
when PMTU is active, touches no other field, and is idempotent on its output. -/
theorem path_mtu_clock_fixed
    {h h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {tick : U64}
    (hRun : Host.path_mtu_clock mem h (Machines.callNow tick) = ok h') :
    h' = { h with now := h'.now } ∧
    h.now.val ≤ h'.now.val ∧
    max (Machines.callNow tick).val h'.now.val = max (Machines.callNow tick).val h.now.val ∧
    ((h'.has_pmtu4 = true ∨ h'.has_pmtu6 = true) → (Machines.callNow tick).val ≤ h'.now.val) ∧
    Host.path_mtu_clock mem h' (Machines.callNow tick) = ok h' := by
  rw [IpLayerPmtu.path_mtu_clock_eq] at hRun
  by_cases hOr : (h.has_pmtu4 || h.has_pmtu6) = true
  · simp only [hOr, ↓reduceIte] at hRun
    unfold Host.tick at hRun
    rw [Machines.call_time_eq, callNow_idemp, bind_ok] at hRun
    by_cases hGt : Machines.callNow tick > h.now
    · simp only [hGt, ↓reduceIte, bind_ok, uncurry_apply_pair, ok.injEq] at hRun
      subst hRun
      have hLt : h.now.val < (Machines.callNow tick).val := hGt
      exact ⟨rfl, by change h.now.val ≤ (Machines.callNow tick).val; omega,
        by change max _ (Machines.callNow tick).val = _; omega,
        fun _ => le_rfl, path_mtu_clock_fixed_of_clock (fun _ => le_rfl)⟩
    · simp only [hGt, ↓reduceIte, bind_ok, uncurry_apply_pair, ok.injEq] at hRun
      subst hRun
      have hLe : (Machines.callNow tick).val ≤ h.now.val := by
        by_contra hLt; exact hGt (show h.now.val < (Machines.callNow tick).val by omega)
      exact ⟨rfl, le_rfl, rfl, fun _ => hLe, path_mtu_clock_fixed_of_clock (fun _ => hLe)⟩
  · simp only [hOr, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hRun
    subst hRun
    have hImp : (h.has_pmtu4 = true ∨ h.has_pmtu6 = true) → (Machines.callNow tick).val ≤ h.now.val :=
      fun hc => (hOr (Bool.or_eq_true _ _ |>.mpr hc)).elim
    exact ⟨rfl, le_rfl, rfl, hImp, path_mtu_clock_fixed_of_clock hImp⟩

end Stages1To4

/-! ## Section 2: Stage 5 (`front_fitting` and `Host.settle_owed`) unconditional idempotence -/

section Stage5

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

/-- The owed ICMP queue `q` is either empty or its head passes the exact
`front_fitting_loop` check at `(entries, link, eff, expiry)`. -/
def IpHeadFitsAt
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (entries : Slice Pmtu6) (link : U32) (eff expiry : U64) : Prop :=
  q.len = 0#usize ∨
    ∃ first o,
      icmp.Icmp.first_bytes mem q = ok first ∧
      (do
        let o6 ← fictionet_proto_ip.ipv6.fixed first
        match o6 with
        | none => ok true
        | some f =>
          do
          let i1 ← path_payload6 entries link f.destination eff expiry
          let i2 ← lift (UScalar.cast .Usize i1)
          let i3 ← i2 + 40#usize
          ok (Slice.len first ≤ i3)) = ok true ∧
      icmp.Icmp.front mem q = ok o

/-- Any successful `front_fitting_loop` returns a ring satisfying `IpHeadFitsAt`
with `len ≤` input `len` and unchanged `count`/`size`. -/
theorem front_fitting_loop_post
    {q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {entries : Slice Pmtu6} {link : U32} {eff expiry : U64}
    {o : Option (layer.Header (fictionet_interface_packets.Frame U32))}
    {mq : Ms} {mb : Mb} {cnt sz st ln : Usize}
    (hRun : icmp.Icmp.front_fitting_loop mem q entries link eff expiry =
      ok (o, mq, mb, cnt, sz, st, ln)) :
    let q' : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 := ⟨mq, mb, cnt, sz, st, ln⟩
    IpHeadFitsAt mem q' entries link eff expiry ∧
    q'.len.val ≤ q.len.val ∧ q'.count = q.count ∧ q'.size = q.size := by
  suffices ∀ n (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6),
      q.len.val = n →
      icmp.Icmp.front_fitting_loop mem q entries link eff expiry =
        ok (o, mq, mb, cnt, sz, st, ln) →
      let q' : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 := ⟨mq, mb, cnt, sz, st, ln⟩
      IpHeadFitsAt mem q' entries link eff expiry ∧
      q'.len.val ≤ q.len.val ∧ q'.count = q.count ∧ q'.size = q.size from
    this q.len.val q rfl hRun
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro q hn hRun
    rw [icmp.Icmp.front_fitting_loop] at hRun
    by_cases hPos : q.len > 0#usize
    · simp only [hPos, ↓reduceIte] at hRun
      obtain ⟨first, hFirst, hRun⟩ := Library.bind_ok_inv hRun
      obtain ⟨o6, hFix, hRun⟩ := Library.bind_ok_inv hRun
      obtain ⟨fits, hFits, hRun⟩ := Library.bind_ok_inv hRun
      cases fits with
      | true =>
        simp only [↓reduceIte] at hRun
        obtain ⟨o1, hFront, hRet⟩ := Library.bind_ok_inv hRun
        obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := by
          simpa only [Prod.mk.injEq] using Library.ok_inj hRet
        exact ⟨Or.inr ⟨first, o1, hFirst, by rw [hFix, bind_ok]; exact hFits, hFront⟩,
          le_rfl, rfl, rfl⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hRun
        obtain ⟨q1, hPop, hRec⟩ := Library.bind_ok_inv hRun
        have hPopFields : q1.len.val + 1 = q.len.val ∧ q1.count = q.count ∧ q1.size = q.size := by
          unfold icmp.Icmp.pop at hPop
          have hNz : q.len ≠ 0#usize := fun e => by have : 0 < q.len.val := hPos; rw [e] at this; cases this
          simp only [hNz, ↓reduceIte] at hPop
          obtain ⟨_, _, hPop⟩ := Library.bind_ok_inv hPop
          obtain ⟨_, _, hPop⟩ := Library.bind_ok_inv hPop
          obtain ⟨i2, hSub, hPop⟩ := Library.bind_ok_inv hPop
          cases Library.ok_inj hPop
          obtain ⟨z, hZ, hVal⟩ := Library.ok_of_spec
            (Usize.sub_spec (x := q.len) (y := 1#usize) (by have : 0 < q.len.val := hPos; scalar_tac))
          cases Library.ok_inj (hSub.symm.trans hZ)
          have h1v : (1#usize).val = 1 := rfl
          dsimp only
          exact ⟨by have : 0 < q.len.val := hPos; omega, rfl, rfl⟩
        obtain ⟨hHead, hLen, hCnt, hSz⟩ := ih q1.len.val (by omega) q1 rfl hRec
        exact ⟨hHead, by omega, hCnt.trans hPopFields.2.1, hSz.trans hPopFields.2.2⟩
    · simp only [hPos, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hRun
      obtain ⟨-, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hRun
      have h0v : (0#usize).val = 0 := rfl
      have hZero : q.len = 0#usize := UScalar.eq_of_val_eq (by have : ¬ 0 < q.len.val := hPos; omega)
      exact ⟨Or.inl hZero, le_rfl, rfl, rfl⟩

/-- When `IpHeadFitsAt` holds, `front_fitting_loop` returns `q` unchanged on iteration 0. -/
theorem front_fitting_loop_fixed_of_headFits
    {q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {entries : Slice Pmtu6} {link : U32} {eff expiry : U64}
    (hFits : IpHeadFitsAt mem q entries link eff expiry) :
    ∃ o, icmp.Icmp.front_fitting_loop mem q entries link eff expiry =
      ok (o, q.queue, q.bytes, q.count, q.size, q.start, q.len) := by
  rw [icmp.Icmp.front_fitting_loop]
  rcases hFits with hZero | ⟨first, o, hFirst, hCheck, hFront⟩
  · have hNotPos : ¬ (q.len > 0#usize) := by rw [hZero]; exact lt_irrefl _
    exact ⟨none, by simp only [hNotPos, ↓reduceIte]⟩
  · by_cases hPos : q.len > 0#usize
    · refine ⟨o, ?_⟩
      simp only [hPos, ↓reduceIte, hFirst, bind_ok]
      obtain ⟨o6, hFix, hTail⟩ := Library.bind_ok_inv hCheck
      rw [hFix, bind_ok]
      cases o6 with
      | none =>
        simp only [bind_ok, ↓reduceIte, hFront]
      | some f =>
        simp only [] at hTail ⊢
        rw [hTail, bind_ok]
        simp only [↓reduceIte, hFront, bind_ok]
    · exact ⟨none, by simp only [hPos, ↓reduceIte]⟩

/-- `Host.settle_owed` leaves `h` unchanged whenever `entries` is its PMTU6
slice and `IpHeadFitsAt` holds at `OrdU64.max (callNow tick) h.now`. -/
theorem host_settle_owed_fixed_of_headFits
    {h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {tick : U64} {entries : Slice Pmtu6}
    (hSlice :
      (do
        let count := if h.has_pmtu6 then h.path_mtu_entries.2 else 0#usize
        let s ← mem.coreconvertAsRefSelf_PathMtu6SlicePmtu6Inst.as_ref h.pmtu6
        core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Pmtu6) s
          { «end» := count }) = ok entries)
    (hFits : IpHeadFitsAt mem h.icmp entries h.payload_max.2
      (core.cmp.impls.OrdU64.max (Machines.callNow tick) h.now) h.config.path_mtu_expiry_ms.2) :
    Host.settle_owed mem h (Machines.callNow tick) = ok h := by
  obtain ⟨s, hRef, hIdx⟩ := Library.bind_ok_inv hSlice
  obtain ⟨o, hLoop⟩ := front_fitting_loop_fixed_of_headFits hFits
  obtain ⟨p1, p2, hPme⟩ : ∃ a b, h.path_mtu_entries = (a, b) := ⟨_, _, rfl⟩
  obtain ⟨m1, m2, hPm⟩ : ∃ a b, h.payload_max = (a, b) := ⟨_, _, rfl⟩
  obtain ⟨e1, e2, hExp⟩ : ∃ a b, h.config.path_mtu_expiry_ms = (a, b) := ⟨_, _, rfl⟩
  unfold Host.settle_owed icmp.Icmp.front_fitting
  by_cases hP6 : h.has_pmtu6 = true
  · simp only [hP6, ↓reduceIte] at hIdx ⊢
    rw [hPme] at hIdx ⊢
    rw [hPm, hExp] at hLoop ⊢
    dsimp only at hIdx hLoop ⊢
    simp only [bind_ok, uncurry_apply_pair, hRef, hIdx, lift, hLoop, bne_self_eq_false,
      Bool.false_eq_true, ↓reduceIte]
    simp only [← hPme, ← hPm, ← hP6]
  · simp only [hP6, Bool.false_eq_true, ↓reduceIte] at hIdx ⊢
    rw [hPm, hExp] at hLoop ⊢
    dsimp only at hLoop ⊢
    simp only [bind_ok, uncurry_apply_pair, hRef, hIdx, lift, hLoop, bne_self_eq_false,
      Bool.false_eq_true, ↓reduceIte]
    have hP6f : h.has_pmtu6 = false := Bool.eq_false_iff.mpr hP6
    simp only [← hPm, ← hP6f]

/-- Unconditional postcondition and idempotence of `Host.settle_owed` at
`callNow tick` whenever `h.now.val < U64.max`. -/
theorem host_settle_owed_post
    {h h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {tick : U64}
    (hNowLt : h.now.val < U64.max)
    (hRun : Host.settle_owed mem h (Machines.callNow tick) = ok h') :
    h' = { h with icmp := h'.icmp, now := h'.now } ∧
    h.now.val ≤ h'.now.val ∧
    max (Machines.callNow tick).val h'.now.val = max (Machines.callNow tick).val h.now.val ∧
    h'.now.val < U64.max ∧
    (∃ entries,
      (do
        let count := if h'.has_pmtu6 then h'.path_mtu_entries.2 else 0#usize
        let s ← mem.coreconvertAsRefSelf_PathMtu6SlicePmtu6Inst.as_ref h'.pmtu6
        core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Pmtu6) s
          { «end» := count }) = ok entries ∧
      IpHeadFitsAt mem h'.icmp entries h'.payload_max.2
        (core.cmp.impls.OrdU64.max (Machines.callNow tick) h'.now) h'.config.path_mtu_expiry_ms.2) ∧
    Host.settle_owed mem h' (Machines.callNow tick) = ok h' := by
  unfold Host.settle_owed at hRun
  obtain ⟨⟨p, count⟩, hCnt, hRun⟩ := Library.bind_ok_inv hRun
  have hpEq : p = h.path_mtu_entries ∧ count = if h.has_pmtu6 then h.path_mtu_entries.2 else 0#usize := by
    by_cases hP6 : h.has_pmtu6 = true
    · simp only [hP6, ↓reduceIte] at hCnt ⊢
      obtain ⟨h1, h2⟩ := Prod.mk.inj (Library.ok_inj hCnt)
      exact ⟨h1.symm, h2.symm⟩
    · simp only [hP6, Bool.false_eq_true, ↓reduceIte] at hCnt ⊢
      obtain ⟨h1, h2⟩ := Prod.mk.inj (Library.ok_inj hCnt)
      exact ⟨h1.symm, h2.symm⟩
  obtain ⟨rfl, rfl⟩ := hpEq
  obtain ⟨s, hRef, hRun⟩ := Library.bind_ok_inv hRun
  obtain ⟨entries, hIdx, hRun⟩ := Library.bind_ok_inv hRun
  simp only [lift, bind_ok] at hRun
  obtain ⟨⟨_, i3⟩, hFF, hTail⟩ := Library.bind_ok_inv hRun
  unfold icmp.Icmp.front_fitting at hFF
  obtain ⟨⟨_, mq, mb, cnt, sz, st, ln⟩, hLoop, hFFEq⟩ := Library.bind_ok_inv hFF
  cases (Prod.mk.inj (Library.ok_inj hFFEq)).2.symm
  obtain ⟨hHead, _, _, _⟩ := front_fitting_loop_post hLoop
  suffices hEx : ∃ n' : U64,
      h' = { h with icmp := ⟨mq, mb, cnt, sz, st, ln⟩, now := n' } ∧
      (n' = h.now ∨ n'.val = max (Machines.callNow tick).val h.now.val) by
    obtain ⟨n', hEq, hn'⟩ := hEx
    subst hEq
    have hMax : core.cmp.impls.OrdU64.max (Machines.callNow tick) n' =
        core.cmp.impls.OrdU64.max (Machines.callNow tick) h.now := by
      apply UScalar.eq_of_val_eq
      simp only [core.cmp.impls.OrdU64.max_val]
      rcases hn' with rfl | hVal
      · rfl
      · rw [hVal]; omega
    have hSlice' :
        (do
          let count := if h.has_pmtu6 then h.path_mtu_entries.2 else 0#usize
          let s ← mem.coreconvertAsRefSelf_PathMtu6SlicePmtu6Inst.as_ref h.pmtu6
          core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Pmtu6) s
            { «end» := count }) = ok entries := by rw [hRef, bind_ok, hIdx]
    have hHead' : IpHeadFitsAt mem ⟨mq, mb, cnt, sz, st, ln⟩ entries h.payload_max.2
        (core.cmp.impls.OrdU64.max (Machines.callNow tick) n') h.config.path_mtu_expiry_ms.2 := by
      rw [hMax]; exact hHead
    have hCallLt := callNow_lt_u64_max tick
    have hB : h.now.val ≤ n'.val ∧
        max (Machines.callNow tick).val n'.val = max (Machines.callNow tick).val h.now.val ∧
        n'.val < U64.max := by
      rcases hn' with rfl | hVal
      · exact ⟨le_rfl, rfl, hNowLt⟩
      · exact ⟨by omega, by rw [hVal]; omega, by omega⟩
    exact ⟨rfl, hB.1, hB.2.1, hB.2.2, ⟨entries, hSlice', hHead'⟩,
      host_settle_owed_fixed_of_headFits hSlice' hHead'⟩
  simp only [uncurry_apply_pair] at hTail
  by_cases hNe : (ln != h.icmp.len) = true
  · simp only [hNe, ↓reduceIte] at hTail
    obtain ⟨⟨_, self1⟩, hTick, hOk⟩ := Library.bind_ok_inv hTail
    cases Library.ok_inj hOk
    unfold Host.tick at hTick
    rw [Machines.call_time_eq, callNow_idemp, bind_ok] at hTick
    by_cases hGt : Machines.callNow tick > h.now
    · simp only [hGt, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hTick
      obtain ⟨-, rfl⟩ := hTick
      have hLt : h.now.val < (Machines.callNow tick).val := hGt
      exact ⟨Machines.callNow tick, rfl, Or.inr (by omega)⟩
    · simp only [hGt, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hTick
      obtain ⟨-, rfl⟩ := hTick
      exact ⟨h.now, rfl, Or.inl rfl⟩
  · simp only [hNe, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hTail
    exact ⟨h.now, hTail.symm, Or.inl rfl⟩

end Stage5

/-! ## Section 3: Stage 7 (`IpPrepareQuietHead`) unconditional extraction -/

section Stage7

variable {R MB : Usize}

/-- Stage 7 of `Ip.prepare` returning `ok (none, s')` unconditionally implies
`s' = self1` and `IpPrepareQuietHead self1 (OrdU64.max (callNow tick) self1.host.now)`,
covering empty, deferred-at-`eff`, and retry-waiting ICMP heads. -/
theorem ip_prepare_tail_quiet_head
    {self1 s' : StackDriven.IpState R MB} {tick : U64}
    (hTail :
      (do
        let o ← icmp.Icmp.front (ipMem R MB) self1.host.icmp
        match o with
        | none => ok (none, self1)
        | some unit =>
          let eff ← lift (core.cmp.impls.OrdU64.max (Machines.callNow tick) self1.host.now)
          match self1.retry with
          | none =>
            if self1.deferred_at = eff then ok (none, self1) else ok (o, self1)
          | some p5 =>
            let (hop, retry) := p5
            let b3 ← icmp.same_hop hop unit.requested.next_hop
            if b3 then
              match retry with
              | layer.Retry.At «at» =>
                if eff >= «at» then
                  let self2 ←
                    Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unblocked
                      (ipMem R MB) self1
                  ok (o, self2)
                else ok (none, self1)
              | layer.Retry.OnLowerProgress => ok (none, self1)
            else
              let self2 ←
                Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.unblocked
                  (ipMem R MB) self1
              ok (o, self2)) = ok (none, s')) :
    s' = self1 ∧
      IpPrepareQuietHead s' (core.cmp.impls.OrdU64.max (Machines.callNow tick) s'.host.now) := by
  obtain ⟨o, hFront, hTail⟩ := Library.bind_ok_inv hTail
  cases o with
  | none =>
    cases (Prod.mk.inj (Library.ok_inj hTail)).2
    exact ⟨rfl, .empty hFront⟩
  | some unit =>
    simp only [lift, bind_ok] at hTail
    cases hRetry : self1.retry with
    | none =>
      rw [hRetry] at hTail
      by_cases hDef : self1.deferred_at =
          core.cmp.impls.OrdU64.max (Machines.callNow tick) self1.host.now
      · simp only [hDef, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hTail
        cases hTail.2
        exact ⟨rfl, .deferred hFront hRetry hDef⟩
      · simp only [hDef, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hTail
        cases hTail.1
    | some p5 =>
      rcases p5 with ⟨hop, retryKind⟩
      rw [hRetry] at hTail
      obtain ⟨b3, hSame, hTail⟩ := Library.bind_ok_inv hTail
      cases b3 with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hTail
        obtain ⟨_, _, hTail⟩ := Library.bind_ok_inv hTail
        cases (Prod.mk.inj (Library.ok_inj hTail)).1
      | true =>
        simp only [↓reduceIte] at hTail
        cases retryKind with
        | OnLowerProgress =>
          cases (Prod.mk.inj (Library.ok_inj hTail)).2
          exact ⟨rfl, .retry hFront hRetry hSame (Or.inl rfl)⟩
        | At due =>
          by_cases hGe : core.cmp.impls.OrdU64.max (Machines.callNow tick) self1.host.now >= due
          · simp only [hGe, ↓reduceIte] at hTail
            obtain ⟨_, _, hTail⟩ := Library.bind_ok_inv hTail
            cases (Prod.mk.inj (Library.ok_inj hTail)).1
          · simp only [hGe, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hTail
            cases hTail.2
            exact ⟨rfl, .retry hFront hRetry hSame
              (Or.inr ⟨due, rfl, Nat.lt_of_not_ge hGe⟩)⟩

end Stage7

#print axioms prepare_want_wake_fixed
#print axioms host_set_now_fixed_of_fields
#print axioms host_set_now_fixed
#print axioms prepare_ident4_fixed
#print axioms path_mtu_clock_fixed_of_clock
#print axioms path_mtu_clock_fixed
#print axioms front_fitting_loop_post
#print axioms front_fitting_loop_fixed_of_headFits
#print axioms host_settle_owed_fixed_of_headFits
#print axioms host_settle_owed_post
#print axioms ip_prepare_tail_quiet_head

end StackGlue.Poll
