import IpLayer.Lemmas.Expire

/-! # `Ip.prepare`: the owed queue settled, then reassembly expiry

This file: `prepare_want_wake_spec`, `prepare_settle_part`, `prepare_expire_part`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReassemble IpLayerSend IpLayerV4 IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerExpire

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- The pending ID deadline is due on the monotonic clock of this call. -/
abbrev identificationDue (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) : Prop :=
  h.ident4_wake.val ≠ 0 ∧ h.ident4_wake.val ≤ max now.val h.now.val

/-- Clearing the retry also moves the native clock to the deadline or later. -/
theorem prepare_identification_clock
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) (bounded : now.val < U64.max) :
    ∃ h',
      (do
        if h.ident4_wake != 0#u64 then
          if h.ident4_wake ≤ now then do
            let (_, next) ← Host.tick mem h now
            ok { next with ident4_wake := 0#u64 }
          else if h.ident4_wake ≤ h.now then do
            let (_, next) ← Host.tick mem h now
            ok { next with ident4_wake := 0#u64 }
          else ok h
        else ok h) = ok h' ∧
      (identificationDue h now → ∃ eff : U64, eff.val = max now.val h.now.val ∧
        h' = { h with now := eff, ident4_wake := 0#u64 }) ∧
      (¬ identificationDue h now → h' = h) := by
  by_cases zero : h.ident4_wake = 0#u64
  · refine ⟨h, by simp [zero], ?_, fun _ => rfl⟩
    intro due
    exact False.elim (due.1 (congrArg UScalar.val zero))
  · have nonzero : h.ident4_wake.val ≠ 0 := fun eq => zero (UScalar.eq_of_val_eq eq)
    have guard : (h.ident4_wake != 0#u64) = true := by simp [zero]
    by_cases called : h.ident4_wake ≤ now
    · obtain ⟨eff, out, post⟩ := host_tick_val mem h now
      have effVal : eff.val = max now.val h.now.val := by
        rw [post.eff_val, Nat.min_eq_left (by omega), Nat.max_comm]
      have due : identificationDue h now := ⟨nonzero, Nat.le_trans called (Nat.le_max_left _ _)⟩
      refine ⟨{ out with ident4_wake := 0#u64 }, ?_, ?_, fun never => absurd due never⟩
      · simp only [guard, called, ↓reduceIte, post.run, bind_ok]; rfl
      · exact fun _ => ⟨eff, effVal, by rw [post.host_eq]⟩
    · by_cases already : h.ident4_wake ≤ h.now
      · obtain ⟨eff, out, post⟩ := host_tick_val mem h now
        have effVal : eff.val = max now.val h.now.val := by
          rw [post.eff_val, Nat.min_eq_left (by omega), Nat.max_comm]
        have due : identificationDue h now := ⟨nonzero, Nat.le_trans already (Nat.le_max_right _ _)⟩
        refine ⟨{ out with ident4_wake := 0#u64 }, ?_, ?_, fun never => absurd due never⟩
        · simp only [guard, called, already, ↓reduceIte, post.run, bind_ok]; rfl
        · exact fun _ => ⟨eff, effVal, by rw [post.host_eq]⟩
      · refine ⟨h, by simp only [guard, called, already, ↓reduceIte], ?_, fun _ => rfl⟩
        intro due
        have hcall : ¬ h.ident4_wake.val ≤ now.val := called
        have hprev : ¬ h.ident4_wake.val ≤ h.now.val := already
        have := due.2
        omega

/-- What the wake update of `Ip.prepare` answers: the wake `ww1` after, from the wake `ww`, the
call time `now` and the clock `hnow`. -/
structure PrepareWantWakePost
    (ww now hnow ww1 : U64) : Prop where
  run : (if ww != core.num.U64.MAX then do
      let eff ← if now > hnow then ok now else ok hnow
      if ww = 0#u64 then do
        let i1 ← core.num.U64.MAX - 1#u64
        if eff < i1 then eff + 1#u64 else ok i1
      else if ww <= eff then ok core.num.U64.MAX else ok ww
    else ok ww) = ok ww1
  ne_zero : ww1 ≠ 0#u64
  /-- A wake still pending stays pending. -/
  ne_max : (ww = 0#u64 ∨ (ww ≠ core.num.U64.MAX ∧ max now.val hnow.val < ww.val)) → ww1 ≠
    core.num.U64.MAX
  weight_le : wantWeight ww1 ≤ wantWeight ww
  /-- Short of the maximum, the wake is after the clock. -/
  after_now : max now.val hnow.val < U64.max - 1 → max now.val hnow.val < ww1.val
  /-- A wake that has passed is cleared. -/
  passed : ww ≠ 0#u64 → ww ≠ core.num.U64.MAX → ww.val ≤ max now.val hnow.val →
    ww1 = core.num.U64.MAX

/-- At the clock's end, the want wake is the clock's end or never. -/
theorem PrepareWantWakePost.late {ww now hnow ww1 : U64} (P : PrepareWantWakePost ww now hnow ww1)
    (hle : U64.max - 1 ≤ max now.val hnow.val) : U64.max - 1 ≤ ww1.val := by
  have hrun := P.run
  have hmax64 : core.num.U64.MAX.val = U64.max := by simp [core.num.U64.MAX, U64.max, U64.numBits]; rfl
  have heff : (if now > hnow then ok now else ok hnow : Result U64) = ok (if now > hnow then now else hnow) := by
    split_ifs <;> rfl
  have hev : (if now > hnow then now else hnow).val = max now.val hnow.val := by
    split_ifs <;> scalar_tac
  obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec
    (U64.sub_spec (x := core.num.U64.MAX) (y := 1#u64) (by scalar_tac))
  have hi1v' : i1.val = U64.max - 1 := by
    have h1 : (1#u64 : U64).val = 1 := rfl
    rw [hi1v.1, hmax64, h1]
  rw [heff] at hrun
  simp only [bind_ok, hi1] at hrun
  generalize hE : (if now > hnow then now else hnow) = E at hrun hev
  by_cases hne : (ww != core.num.U64.MAX) = true
  · simp only [hne, ↓reduceIte] at hrun
    by_cases hz : ww = 0#u64
    · simp only [hz, ↓reduceIte] at hrun
      by_cases hlt : E < i1
      · exfalso
        have : E.val < i1.val := hlt
        omega
      · simp only [hlt, ↓reduceIte, ok.injEq] at hrun
        subst hrun
        omega
    · simp only [hz, ↓reduceIte] at hrun
      by_cases hl : ww ≤ E
      · simp only [hl, ↓reduceIte, ok.injEq] at hrun
        subst hrun
        rw [hmax64]; omega
      · simp only [hl, ↓reduceIte, ok.injEq] at hrun
        subst hrun
        have : ¬ ww.val ≤ E.val := hl
        omega
  · simp only [hne, ↓reduceIte, ok.injEq, Bool.false_eq_true] at hrun
    have hmx : ww = core.num.U64.MAX := by
      by_contra h
      exact hne (bne_iff_ne.mpr h)
    subst hrun
    rw [hmx, hmax64]; omega

theorem prepare_want_wake_spec (ww now hnow : U64) :
    ∃ ww1 : U64, PrepareWantWakePost ww now hnow ww1 := by
  have hmax64 : core.num.U64.MAX.val = U64.max := by simp [core.num.U64.MAX, U64.max, U64.numBits]; rfl
  have hmax_ge : 2 ≤ U64.max := by simp [U64.max, U64.numBits]
  have hmax_ne0 : core.num.U64.MAX ≠ 0#u64 := by decide
  by_cases hne : (ww != core.num.U64.MAX) = true
  · have hww_ne_max : ww ≠ core.num.U64.MAX := by
      intro h; simp [h] at hne
    let eff : U64 := if now > hnow then now else hnow
    have heff_ok : (if now > hnow then ok now else ok hnow) = ok eff := by
      dsimp only [eff]; split_ifs <;> rfl
    have heff_val : eff.val = max now.val hnow.val := by
      dsimp only [eff]; split_ifs <;> scalar_tac
    by_cases hz : ww = 0#u64
    · subst hz
      obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec
        (U64.sub_spec (x := core.num.U64.MAX) (y := 1#u64) (by decide))
      have hi1_val : i1.val = U64.max - 1 := by
        have h1v : (1#u64 : U64).val = 1 := rfl
        rw [hi1v.1, hmax64, h1v]
      by_cases hlt : eff < i1
      · obtain ⟨ww1, hww1, hww1v⟩ := ok_of_spec
          (U64.add_spec (x := eff) (y := 1#u64) (by scalar_tac))
        have hww1_val : ww1.val = eff.val + 1 := by
          have h1v : (1#u64 : U64).val = 1 := rfl
          rw [hww1v, h1v]
        refine ⟨ww1,
            { run := by
                simp only [hne, ↓reduceIte]; rw [heff_ok, bind_ok]; rw [hi1, bind_ok]
                simp only [hlt, ↓reduceIte, hww1],
              ne_zero := ?_, ne_max := ?_, weight_le := ?_, after_now := ?_,
              passed := fun h => absurd rfl h }⟩
        · intro h0; have : ww1.val = 0 := by rw [h0]; rfl
          omega
        · intro _ hm; have : ww1.val = U64.max := by rw [hm, hmax64]
          have : eff.val < i1.val := hlt
          omega
        · unfold wantWeight; simp only [↓reduceIte]; split_ifs <;> omega
        · intro _; omega
      · refine ⟨i1,
            { run := by
                simp only [hne, ↓reduceIte]; rw [heff_ok, bind_ok]; rw [hi1, bind_ok]
                simp only [hlt, ↓reduceIte],
              ne_zero := ?_, ne_max := ?_, weight_le := ?_, after_now := ?_,
              passed := fun h => absurd rfl h }⟩
        · intro h0; have : i1.val = 0 := by rw [h0]; rfl
          omega
        · intro _ hm; have : i1.val = U64.max := by rw [hm, hmax64]
          omega
        · unfold wantWeight; simp only [↓reduceIte]; split_ifs <;> omega
        · intro hltm; exfalso; apply hlt; show eff.val < i1.val; omega
    · by_cases hle : ww <= eff
      · refine ⟨core.num.U64.MAX,
            { run := by
                simp only [hne, ↓reduceIte]; rw [heff_ok, bind_ok]; simp only [hz, ↓reduceIte]
                simp only [hle, ↓reduceIte],
              ne_zero := hmax_ne0,
              ne_max := fun h => h.elim (fun h0 => absurd h0 hz) (fun ⟨_, hlt⟩ => by
                have hle' : ww.val ≤ eff.val := hle
                omega),
              weight_le := ?_, after_now := ?_, passed := fun _ _ _ => rfl }⟩
        · unfold wantWeight; simp [hz, hww_ne_max, hmax_ne0]
        · intro hltm; rw [hmax64]; omega
      · refine ⟨ww,
            { run := by
                simp only [hne, ↓reduceIte]; rw [heff_ok, bind_ok]; simp only [hz, ↓reduceIte]
                simp only [hle, ↓reduceIte],
              ne_zero := hz, ne_max := fun _ => hww_ne_max, weight_le := le_refl _,
              after_now := ?_, passed := ?_ }⟩
        · intro _; rw [← heff_val]; scalar_tac
        · intro _ _ hlem; exfalso; apply hle; rw [← heff_val] at hlem; scalar_tac
  · have hww_max : ww = core.num.U64.MAX := by
      have h1 : (ww != core.num.U64.MAX) = false := Bool.eq_false_iff.mpr hne
      exact of_decide_eq_true (by simpa [bne] using h1)
    refine ⟨ww,
        { run := by simp only [hne, Bool.false_eq_true, ↓reduceIte],
          ne_zero := by rw [hww_max]; exact hmax_ne0,
          ne_max := fun h => h.elim (fun h0 => by rw [hww_max] at h0; exact absurd h0 hmax_ne0)
            (fun ⟨hne', _⟩ => absurd hww_max hne'),
          weight_le := le_refl _, after_now := fun hltm => by rw [hww_max, hmax64]; omega,
          passed := fun _ h => absurd hww_max h }⟩

/-- What the settle part of `Ip.prepare` leaves: the host `h1` and the records `q1`, after the
held messages `ds` were dropped (`outTooBig`). -/
structure PrepareSettlePost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (now : U64)
    (h0 : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (h1 : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q1 : Whole.State)
    (ds : List StackBoundary.Frame) : Prop where
  run : (if h0.icmp.len != 0#usize then Host.settle_owed mem h0 now else ok h0) = ok h1
  inv : IpInv mem c e4 e6 g4 g6 { s with host := h1 } q1
  runs : Machines.Rfc.Runs (· = q) (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices)
    (ds.map (Whole.Ev.outTooBig (max (min now.val (U64.max - 1)) h0.now.val))) q1
  /-- Only the owed queue of the records changes. -/
  state_eq : q1 = { q with owed := q1.owed }
  /-- What is left owed is the queue after its longest outgrown prefix. -/
  rest : q1.owed = q.owed.dropWhile (IpLayerFrontFitting.outgrown (q.cfg6 (hostOf c e4 e6 g4 g6))
    q.paths)
  want_wake_eq : h1.want_wake = h0.want_wake
  ident4_wake_eq : h1.ident4_wake = h0.ident4_wake
  icmp_count_eq : h1.icmp.count = h0.icmp.count
  /-- Each drop takes one message off the ring. -/
  icmp_len : h1.icmp.len.val + ds.length = h0.icmp.len.val
  /-- With nothing expired, the clock is kept. -/
  now_kept : ds = [] → h1.now = h0.now
  /-- When anything expired, the clock is at the expiry time. -/
  now_eq : ds ≠ [] → h1.now.val = max (min now.val (U64.max - 1)) h0.now.val
  /-- The head message left fits its path. -/
  fits : ∀ f rest, q1.owed = f :: rest →
    decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) = true →
      f.bytes.length ≤ min (q1.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
          (q1.paths.sendLimit (q1.cfg6 (hostOf c e4 e6 g4 g6)) (Whole.key6 f.bytes))
  /-- A message the owed queue settles to is left in the ring. -/
  left : IpLayerFrontFitting.LeftOwed mem h0 now → 0 < h1.icmp.len.val

/-- The settle part of `Ip.prepare` from the host `h0` (in `s`) and the records
`q`, whose learned estimates were aged to the clock the queue is settled at
(`max now h0.now`, once one is learned): when anything is owed, `Host.settle_owed`
drops `ds`, exactly the longest outgrown prefix of the queue (`outTooBig` at
`max now h0.now`), and the head left fits its path; with nothing owed, nothing
changes. -/
theorem prepare_settle_part
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (now : U64)
    (h0 : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (hinv0 : IpInv mem c e4 e6 g4 g6 { s with host := h0 } q)
    (aged : h0.has_pmtu6 = true → q.aged = max now.val h0.now.val) :
    ∃ (h1 : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q1 : Whole.State) (ds : List StackBoundary.Frame), PrepareSettlePost mem c e4 e6 g4 g6 s q now h0 h1 q1 ds := by
  by_cases hz : (h0.icmp.len != 0#usize) = true
  · obtain ⟨settled⟩ :=
      IpLayerFrontFitting.settle_owed_spec mem c e4 e6 g4 g6 { s with host := h0 } q now
        (max (min now.val (U64.max - 1)) h0.now.val) hinv0 aged
    have hsettle := settled.run; have hft := settled.settled
    have hfr := settled.fitted trivial
    have hnnil := settled.none_dropped; have hncons := settled.now_eq
    have hinv1 := settled.inv
    exact ⟨{ h0 with icmp := settled.ring, now := settled.clock }, settled.state, settled.drops,
        { run := by simp only [hz, ↓reduceIte]; exact hsettle, inv := hinv1, runs := hft.runs,
          state_eq := hft.stateEq, rest := hfr.rest, want_wake_eq := rfl, ident4_wake_eq := rfl,
          icmp_count_eq := hft.count, icmp_len := hft.len, now_kept := hnnil, now_eq := hncons,
          fits := hfr.fits, left := fun hl => settled.ring_pos hl }⟩
  · have hz0 : h0.icmp.len.val = 0 := by
      have h1 : (h0.icmp.len != 0#usize) = false := Bool.eq_false_iff.mpr hz
      have h2 : h0.icmp.len = 0#usize := of_decide_eq_true (by simpa [bne] using h1)
      rw [h2]; rfl
    have hq : q.owed = [] := by
      have := hinv0.owed.frames_len
      exact List.eq_nil_of_length_eq_zero (by change q.owed.length = h0.icmp.len.val at this; omega)
    exact ⟨h0, q, [],
        { run := by simp only [hz, Bool.false_eq_true, ↓reduceIte], inv := hinv0, runs := .nil rfl,
          state_eq := rfl, rest := by rw [hq]; rfl, want_wake_eq := rfl, ident4_wake_eq := rfl, icmp_count_eq := rfl,
          icmp_len := by simp, now_kept := fun _ => rfl, now_eq := fun h => absurd rfl h,
          fits := fun f rest h => (by rw [hq] at h; cases h),
          left := fun hl => by
            obtain ⟨P⟩ := IpLayerFrontFitting.settle_owed_drops_spec mem c e4 e6 g4 g6 { s with host := h0 } q
              now 0 hinv0
            have hpos := P.ring_pos hl
            have hlen := P.settled.len
            change P.ring.len.val + P.drops.length = h0.icmp.len.val at hlen
            omega }⟩

/-- What the expiry part of `Ip.prepare` leaves: `s2` and the records `q2`, after the expiry events
`es` at `max now s1.host.now`. -/
structure PrepareExpirePost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s1 : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q1 : Whole.State) (now : U64)
    (s2 : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q2 : Whole.State) (es : List Whole.Ev) : Prop where
  run : (if s1.reasm.earliest != core.num.U64.MAX then do
      let eff ← if now > s1.host.now then ok now else ok s1.host.now
      let i2 ← reasm.Reassembly.wake mem s1.reasm
      if i2 <= eff then Ip.expire mem s1 eff
      else ok s1
    else ok s1) = ok s2
  inv : IpInv mem c e4 e6 g4 g6 s2 q2
  /-- The IPv6 reassembly records stay well formed. -/
  inv6 : ReasmV6Inv (hostOf c e4 e6 g4 g6) q2.reasm
  want_wake_eq : s2.host.want_wake = s1.host.want_wake
  ident4_wake_eq : s2.host.ident4_wake = s1.host.ident4_wake
  deferred_eq : s2.deferred_at = s1.deferred_at
  retry_eq : s2.retry = s1.retry
  icmp_count_eq : s2.host.icmp.count = s1.host.icmp.count
  /-- With nothing expired, the clock is kept. -/
  now_kept : es = [] → s2.host.now = s1.host.now
  /-- When anything expired, the clock is at the expiry time. -/
  now_eq : es ≠ [] → s2.host.now.val = max now.val s1.host.now.val
  /-- Each expiry frees one active slot. -/
  active_slots : activeSlots mem s2 + es.length = activeSlots mem s1
  /-- Each expiry owes at most one ICMP message. -/
  icmp_len_le : s2.host.icmp.len.val ≤ s1.host.icmp.len.val + es.length
  /-- No reassembly record is added. -/
  reasm_sub : ∀ kr ∈ q2.reasm, kr ∈ q1.reasm
  /-- Short of the maximum, the next reassembly wake is after the expiry time. -/
  earliest_after : max now.val s1.host.now.val < U64.max - 1 →
    max now.val s1.host.now.val < s2.reasm.earliest.val
  /-- At the clock's end, the next reassembly wake is the clock's end or never. -/
  earliest_late : U64.max - 1 ≤ max now.val s1.host.now.val → U64.max - 1 ≤ s2.reasm.earliest.val
  /-- When a deadline was due, an active slot is freed. -/
  progress : s1.reasm.earliest.val ≤ max now.val s1.host.now.val →
    max now.val s1.host.now.val < U64.max →
    (s1.reasm.earliest.val < U64.max - 1 ∨ ∀ kr ∈ q1.reasm, kr.2.first + timeout (hostOf c e4 e6 g4 g6) kr.1 < U64.max) →
    activeSlots mem s2 < activeSlots mem s1
  runs : Machines.Rfc.Runs (· = q1) (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) es q2
  /-- The expiry events take nothing, give nothing, and happen at the expiry time. -/
  io : ∀ e ∈ es, QuietAt c e4 e6 g4 g6 e (max now.val s1.host.now.val)
  /-- Every reassembly that remains is not yet due. -/
  not_due : ∀ kr ∈ q2.reasm, max now.val s1.host.now.val < kr.2.first + timeout (hostOf c e4 e6 g4
    g6) kr.1
  /-- The records only grow (what is owed, sent and recorded). -/
  grows : Grows q1 q2

/-- The expiry part of `Ip.prepare` from `s1` and the records `q1`: when the
queue has room and a reassembly deadline is due at `max now s1.host.now`,
`Ip.expire` runs (`es`, at that time); otherwise nothing changes. -/
theorem prepare_expire_part
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s1 : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q1 : Whole.State) (now : U64)
    (hinv1 : IpInv mem c e4 e6 g4 g6 s1 q1)
    (hinv6_1 : ReasmV6Inv (hostOf c e4 e6 g4 g6) q1.reasm)
    (hunfq : ∀ e ∈ q1.reasm, ¬ ∃ n z, Finished e.2 n z)
    (hlt : max now.val s1.host.now.val < U64.max) :
    ∃ s2 q2, ∃ es : List Whole.Ev, PrepareExpirePost mem c e4 e6 g4 g6 s1 q1 now s2 q2 es := by
  by_cases hne : (s1.reasm.earliest != core.num.U64.MAX) = true
  · let eff : U64 := if now > s1.host.now then now else s1.host.now
    have heff_ok : (if now > s1.host.now then ok now else ok s1.host.now) = ok eff := by
      dsimp only [eff]; split_ifs <;> rfl
    have heff_val : eff.val = max now.val s1.host.now.val := by
      dsimp only [eff]; split_ifs <;> scalar_tac
    have hrw : reasm.Reassembly.wake mem s1.reasm = ok s1.reasm.earliest := rfl
    by_cases hdue : s1.reasm.earliest <= eff
    · obtain ⟨s2, q2, es, hexpPost⟩ :=
        ip_expire_spec mem c e4 e6 g4 g6 s1 q1 eff hinv1 hinv6_1 hunfq (by omega) (by rw [heff_val]; exact hlt)
      have hexp := hexpPost.run; have hinv2 := hexpPost.inv; have hinv6_2 := hexpPost.inv6
      have hww2 := hexpPost.want_wake_eq; have hcnt2 := hexpPost.icmp_count_eq
      have hnil2 := hexpPost.none_expired; have hcons2 := hexpPost.now_eq
      have hact2 := hexpPost.active_slots; have hlen2 := hexpPost.icmp_len_le
      have hsub2 := hexpPost.reasm_sub; have hearl2 := hexpPost.earliest_after
      have hprog2 := hexpPost.progress; have hruns2 := hexpPost.runs; have hio2 := hexpPost.io
      have hndue2 := hexpPost.not_due; have hgrow2 := hexpPost.grows
      exact ⟨s2, q2, es,
          { run := by
              simp only [hne, ↓reduceIte]; rw [heff_ok, bind_ok, hrw, bind_ok]
              simp only [hdue, ↓reduceIte]; exact hexp, inv := hinv2, inv6 := hinv6_2, want_wake_eq := hww2,
            ident4_wake_eq := hexpPost.ident4_wake_eq, deferred_eq := hexpPost.deferred_eq,
            retry_eq := hexpPost.retry_eq, icmp_count_eq := hcnt2, now_kept := fun h => by rw [hnil2 h],
            now_eq := fun h => by rw [hcons2 h, heff_val], active_slots := hact2,
            icmp_len_le := hlen2, reasm_sub := hsub2,
            earliest_after := fun hlt => by rw [← heff_val] at hlt ⊢; exact hearl2 hlt,
            earliest_late := fun hle => by rw [← heff_val] at hle; exact hexpPost.earliest_late hle,
            progress := fun hle hlt hdl => hprog2 (by rw [heff_val]; exact hle) (by rw [heff_val]; exact hlt) hdl,
            runs := hruns2,
            io := (fun e he => by
              have hq := hio2 e he
              exact { hq with time := by rw [← heff_val]; exact hq.time }),
            not_due := (fun kr hkr => by rw [← heff_val]; exact hndue2 kr hkr), grows := hgrow2 }⟩
    · have hlt_e : eff.val < s1.reasm.earliest.val := by
        have : ¬ s1.reasm.earliest.val ≤ eff.val := fun h => hdue (by scalar_tac)
        omega
      exact ⟨s1, q1, [],
          { run := by
              simp only [hne, ↓reduceIte]; rw [heff_ok, bind_ok, hrw, bind_ok]; simp [hdue], inv := hinv1, inv6 := hinv6_1, want_wake_eq := rfl, ident4_wake_eq := rfl, deferred_eq := rfl, retry_eq := rfl, icmp_count_eq := rfl, now_kept := fun _ => rfl, now_eq := fun h => absurd rfl h,
            active_slots := by simp, icmp_len_le := by omega, reasm_sub := fun _ hm => hm,
            earliest_after := fun _ => by rw [← heff_val]; exact hlt_e,
            earliest_late := fun hle => by rw [← heff_val] at hle; have := hlt_e; omega,
            progress := fun hle _ _ => absurd (by rw [← heff_val] at hle; scalar_tac : s1.reasm.earliest <= eff) hdue,
            runs := .nil rfl, io := (fun _ h => nomatch h),
            not_due := (fun kr hkr => by
              obtain ⟨hle, _⟩ := earliest_le_first_timeout mem c e4 e6 g4 g6 s1 q1 hinv1 kr hkr
              rw [← heff_val]; omega),
            grows := grows_refl q1 }⟩
  · have hemax : s1.reasm.earliest = core.num.U64.MAX := by
      have h1 : (s1.reasm.earliest != core.num.U64.MAX) = false := Bool.eq_false_iff.mpr hne
      exact of_decide_eq_true (by simpa [bne] using h1)
    have hemax_v : s1.reasm.earliest.val = U64.max := by
      rw [hemax]; simp [U64.max, U64.numBits]; rfl
    exact ⟨s1, q1, [],
        { run := by simp [hne], inv := hinv1, inv6 := hinv6_1, want_wake_eq := rfl, ident4_wake_eq := rfl, deferred_eq := rfl, retry_eq := rfl, icmp_count_eq := rfl, now_kept := fun _ => rfl, now_eq := fun h => absurd rfl h,
          active_slots := by simp, icmp_len_le := by omega, reasm_sub := fun _ hm => hm,
          earliest_after := fun hlt => by rw [hemax_v]; omega,
          earliest_late := fun _ => by rw [hemax_v]; omega,
          progress := fun hle hlt _ => by omega, runs := .nil rfl, io := (fun _ h => nomatch h),
          not_due := (fun kr hkr => by
            obtain ⟨_, hlt⟩ := earliest_le_first_timeout mem c e4 e6 g4 g6 s1 q1 hinv1 kr hkr
            omega),
          grows := grows_refl q1 }⟩

end IpLayerExpire
