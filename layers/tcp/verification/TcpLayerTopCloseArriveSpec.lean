import TcpLayerTopTimersTickCalmMask
import TcpLayerTopTimersRtoSpecs
import TcpLayerTopCloseSpec
import TcpLayerAcceptable
import TcpLayerTopInv
import TcpLayerTopAssembly
import TcpLayerTopStart

/-! # Per-function `*_spec` lemmas for Phase 3 arrival (`arrive_close_fin`)

Thin, total, named-projection specifications of the Phase-3-exclusive arrival
functions in `arrive.rs`, `conn.rs`, `alive.rs`, and `lib.rs`:

* `arm_idle_general_spec`: `alive.Conn.arm_idle` in every state.
* `enter_time_wait_spec`: `conn.Conn.enter_time_wait` (`timers.time_wait` + `tw_at_far` exact).
* `can_reopen_time_wait_spec`: `arrive.Conn.can_reopen_time_wait` (RFC 6191 §2).
* `time_wait_again_spec`: `arrive.Conn.time_wait_again` (`restartsTimeWait` dup FIN).
* `after_ack_spec`: `arrive.Conn.after_ack` (`FinWait1 → FinWait2`, `Closing → TimeWait`, `LastAck → Closed + Normal`).
* `arrive_fin_spec`: `arrive.Conn.arrive_fin` (`Established → CloseWait`, `FinWait1 → TimeWait/Closing/CloseWait`, `FinWait2 → TimeWait`, dup FIN).
* `row_would_owe_reset_phase3_spec`: `Tcp.row_would_owe_reset` on Phase 3 states.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopCloseSpec
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveSpec

/-- A pending congestion echo requires negotiated ECN. The same assertion
applies to the pair of fields saved when TIME-WAIT is reopened. -/
def EchoNegotiated (agreed : conn.Agreed) (ecn : conn.EcnState) : Prop :=
  ecn.ece_owed = true → agreed.ecn = .On

theorem EchoNegotiated.off {agreed : conn.Agreed} {ecn : conn.EcnState}
    (echo : EchoNegotiated agreed ecn) (off : agreed.ecn = .Off) :
    ecn.ece_owed = false := by
  cases owed : ecn.ece_owed
  · rfl
  · cases off.symm.trans (echo owed)

/-- The live and saved congestion echo fields of a row. An empty saved
incarnation also satisfies the assertion because its echo is cleared. -/
def EchoRow {B E : Type} (row : conn.Conn B E) : Prop :=
  EchoNegotiated row.agreed row.ecn ∧ EchoNegotiated row.reopen.saved.agreed row.reopen.saved.ecn

theorem EchoRow.frame {B E : Type} {row next : conn.Conn B E}
    (echo : EchoRow row) (agreed : next.agreed.ecn = row.agreed.ecn)
    (owed : next.ecn.ece_owed = row.ecn.ece_owed)
    (saved : next.reopen.saved = row.reopen.saved) : EchoRow next := by
  unfold EchoRow EchoNegotiated at echo ⊢
  rw [agreed, owed, saved]
  exact echo

private theorem saved_none_echo {saved : conn.TimeWaitSaved}
    (run : conn.TimeWaitSaved.NONE = ok saved) : EchoNegotiated saved.agreed saved.ecn := by
  unfold conn.TimeWaitSaved.NONE at run
  obtain ⟨_, _, run⟩ := TcpLayerScoreboard.bind_ok_inv run
  obtain ⟨_, _, run⟩ := TcpLayerScoreboard.bind_ok_inv run
  obtain rfl := (Result.ok_injective run).symm
  intro owed
  exact absurd owed (by simp [conn.EcnState.OFF])

theorem reopen_none_echo {reopen : conn.ReopenState}
    (run : conn.ReopenState.NONE = ok reopen) :
    EchoNegotiated reopen.saved.agreed reopen.saved.ecn := by
  unfold conn.ReopenState.NONE at run
  obtain ⟨_, saved, run⟩ := TcpLayerScoreboard.bind_ok_inv run
  obtain rfl := (Result.ok_injective run).symm
  exact saved_none_echo saved

/-- Every occupied row in the host carries its live and saved echo facts. -/
def RowsEcho {M B E R O : Type} (mem : memory.Memory M B E R O) (s : Tcp M B E R O) : Prop :=
  ∀ i row, SlotSome mem s i row → EchoRow row

theorem RowsEcho.frame {M B E R O : Type} {mem : memory.Memory M B E R O}
    {s next : Tcp M B E R O} (echo : RowsEcho mem s) (rows : next.rows = s.rows) :
    RowsEcho mem next := by
  intro i row slot
  unfold SlotSome at slot
  rw [rows] at slot
  exact echo i row slot

theorem RowsEcho.at_read {M B E R O : Type} {mem : memory.Memory M B E R O}
    {s : Tcp M B E R O} {i n : Usize} {row : conn.Conn B E}
    (rowLaw : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (echo : RowsEcho mem s)
    (count : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok n)
    (read : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows i = ok (some row)) :
    EchoRow row := by
  have inside : i.val < n.val := by
    apply Nat.lt_of_not_ge
    intro outside
    rw [rowLaw.2.2.1 s.rows n i count outside] at read
    cases Result.ok_injective read
  exact echo i row ⟨n, count, inside, read⟩

theorem RowsEcho.picked {M B E R O : Type} {mem : memory.Memory M B E R O}
    {s : Tcp M B E R O} {i n : Usize} {row : conn.Conn B E}
    {back : Option (conn.Conn B E) → R}
    (rowLaw : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (echo : RowsEcho mem s)
    (count : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok n)
    (selected :
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows i = ok (some row, back)) :
    EchoRow row := by
  obtain ⟨_, _, read, actual⟩ := rowLaw.1 s.rows i
  have stored := (Prod.mk.inj (Result.ok_injective (actual.symm.trans selected))).1
  rw [stored] at read
  exact echo.at_read rowLaw count read

theorem RowsEcho.of_row_set {M B E R O : Type} {mem : memory.Memory M B E R O}
    {s next : Tcp M B E R O} {i : Usize} {row : conn.Conn B E}
    (echo : RowsEcho mem s)
    (write : TcpLayerTopCloseSpec.RowSet mem s.rows next.rows i row)
    (after : EchoRow row) : RowsEcho mem next := by
  rintro j actual ⟨n, countNext, idx, lookup⟩
  rw [write.1] at countNext
  rw [write.2 j] at lookup
  by_cases same : j = i
  · subst j
    simp only [↓reduceIte] at lookup
    obtain rfl := Option.some.inj (Result.ok_injective lookup)
    exact after
  · simp only [same, ↓reduceIte] at lookup
    exact echo j actual ⟨n, countNext, idx, lookup⟩

/-- The actual arena setter replaces the selected echo facts with those of
the row written, and leaves every other slot covered by the old host. -/
theorem RowsEcho.store {M B E R O : Type} {mem : memory.Memory M B E R O}
    {s next : Tcp M B E R O} {i : Usize} {old row : conn.Conn B E}
    {back : Option (conn.Conn B E) → R}
    (rowLaw : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (echo : RowsEcho mem s)
    (selected :
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows i = ok (some old, back))
    (write : next.rows = back (some row)) (after : EchoRow row) :
    RowsEcho mem next := by
  obtain ⟨count, read⟩ := rowLaw.2.1 s.rows i old back selected row
  refine echo.of_row_set (i := i) ?_ after
  rw [write]
  exact ⟨count, read⟩

section conn
variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

theorem reset_closed_echo_row {c row : conn.Conn B E}
    (run : conn.Conn.reset_closed_in_place iR iM eR eM c = ok row) : EchoRow row := by
  unfold conn.Conn.reset_closed_in_place at run
  obtain ⟨_, _, run⟩ := TcpLayerScoreboard.bind_ok_inv run
  obtain ⟨_, _, run⟩ := TcpLayerScoreboard.bind_ok_inv run
  obtain ⟨_, _, run⟩ := TcpLayerScoreboard.bind_ok_inv run
  obtain ⟨_, _, run⟩ := TcpLayerScoreboard.bind_ok_inv run
  obtain ⟨_, _, run⟩ := TcpLayerScoreboard.bind_ok_inv run
  obtain ⟨_, clearSaved, run⟩ := TcpLayerScoreboard.bind_ok_inv run
  obtain ⟨_, _, run⟩ := TcpLayerScoreboard.bind_ok_inv run
  obtain rfl := (Result.ok_injective run).symm
  exact ⟨fun owed => absurd owed (by simp [conn.EcnState.OFF]), reopen_none_echo clearSaved⟩

theorem close_row_echo {c row : conn.Conn B E}
    (run : arrive.Conn.close_row iR iM eR eM c = ok row)
    (echo : EchoNegotiated c.agreed c.ecn) : EchoRow row := by
  obtain ⟨_, _, clearSaved, selected, closed, _⟩ :=
    TcpLayerTopTimersTickRow.close_row_spec iR iM eR eM c
  have same := Result.ok_injective (run.symm.trans selected)
  rw [same, closed]
  exact ⟨echo, reopen_none_echo clearSaved⟩

theorem listen_again_echo {c row : conn.Conn B E}
    (run : arrive.Conn.listen_again iR iM eR eM c = ok row)
    (echo : EchoNegotiated c.agreed c.ecn) : EchoRow row := by
  obtain ⟨_, _, clearSaved, selected, listening, _⟩ :=
    TcpLayerTopTimersTickRto.listen_again_spec iR iM eR eM c
  have same := Result.ok_injective (run.symm.trans selected)
  rw [same, listening]
  exact ⟨echo, reopen_none_echo clearSaved⟩

private theorem idle_on_spec (x : conn.Conn B E) :
    alive.Conn.idle_on iR iM eR eM x =
      ok (match x.idle with | conn.Idle.Off => false | conn.Idle.On => true) := by
  unfold alive.Conn.idle_on
  cases x.idle <;> rfl

/-! ## `seq.lt32`, `arrive.has`, and general `alive.Conn.arm_idle` -/

theorem arrive_has_spec (flags bit : U8) :
    arrive.has flags bit = ok ((flags &&& bit) != 0#u8) := by
  unfold arrive.has
  simp [lift]

theorem seq_lt32_spec (a b : U32) :
    seq.lt32 a b = ok (TcpProtoSpec.lt32 (UInt32.ofNat a.val) (UInt32.ofNat b.val)) := by
  unfold seq.lt32
  rw [← TcpProtoSpec.SerialEquivalence.lt32_eq]
  unfold TcpProtoSpec.Before.lt32
  simp only [lift, bind_ok]
  have hsub : (core.num.U32.wrapping_sub b a).val =
      (UInt32.ofNat b.val - UInt32.ofNat a.val).toNat := by
    change (b.bv - a.bv).toNat = (BitVec.ofNat 32 b.val - BitVec.ofNat 32 a.val).toNat
    have ha : BitVec.ofNat 32 a.val = a.bv := by apply BitVec.eq_of_toNat_eq; simp [a.hBounds]
    have hb : BitVec.ofNat 32 b.val = b.bv := by apply BitVec.eq_of_toNat_eq; simp [b.hBounds]
    rw [ha, hb]
  congr 1
  have h1 : (0#u32 < core.num.U32.wrapping_sub b a) ↔
      0 < (UInt32.ofNat b.val - UInt32.ofNat a.val).toNat := by
    change 0 < (core.num.U32.wrapping_sub b a).val ↔ _; rw [hsub]
  have h2 : (core.num.U32.wrapping_sub b a < 2147483648#u32) ↔
      (UInt32.ofNat b.val - UInt32.ofNat a.val).toNat < 2 ^ 31 := by
    change (core.num.U32.wrapping_sub b a).val < 2147483648 ↔ _; rw [hsub]; rfl
  by_cases hc1 : 0 < (UInt32.ofNat b.val - UInt32.ofNat a.val).toNat <;>
    by_cases hc2 : (UInt32.ofNat b.val - UInt32.ofNat a.val).toNat < 2 ^ 31
  · have ha1 : 0#u32 < core.num.U32.wrapping_sub b a := h1.mpr hc1
    have ha2 : core.num.U32.wrapping_sub b a < 2147483648#u32 := h2.mpr hc2
    simp only [ha1, ha2, hc1, hc2, decide_true, Bool.and_self]
  · have ha2 : ¬ (core.num.U32.wrapping_sub b a < 2147483648#u32) := mt h2.mp hc2
    simp only [ha2, hc2, decide_false, Bool.and_false]
  · have ha1 : ¬ (0#u32 < core.num.U32.wrapping_sub b a) := mt h1.mp hc1
    simp only [ha1, hc1, decide_false, Bool.false_and]
  · have ha1 : ¬ (0#u32 < core.num.U32.wrapping_sub b a) := mt h1.mp hc1
    simp only [ha1, hc1, decide_false, Bool.false_and]

/-- Pure `U64` value computed by `alive.Conn.user_timeout_deadline` in any state. -/
def userTimeoutVal (c : conn.Conn B E) : U64 :=
  if c.user_timeout_ms = seq.FAR then seq.FAR
  else if match c.state with | .Closed | .Listen | .TimeWait => true | _ => false then seq.FAR
  else if ((c.send.window = 0#u64) && (match c.probe_answered with | .Yes => true | .No => false)) &&
      (c.send.una > c.send.iss) then seq.FAR
  else if c.send.max > c.send.una then core.num.U64.saturating_add c.outstanding_since c.user_timeout_ms
  else if (c.keep_alive_ms != seq.FAR) && (c.probes_unanswered >= 2#u8) then
    max64Val (core.num.U64.saturating_add c.last_heard c.user_timeout_ms)
      (core.num.U64.saturating_add c.keep_alive_from (connRtoU64 c))
  else seq.FAR

/-- Pure `U64` keep-alive deadline computed by `alive.Conn.arm_idle` in any state. -/
def keepAliveVal (c : conn.Conn B E) : U64 :=
  match c.keep_alive_owed with
  | .Owed => seq.FAR
  | .No =>
    let eligible := match c.state with | .Established | .FinWait2 | .CloseWait => true | _ => false
    if (c.keep_alive_ms = seq.FAR) || !eligible || (c.send.max != c.send.una) then seq.FAR
    else
      let by_idle := core.num.U64.saturating_add c.keep_alive_from c.keep_alive_ms
      if c.probes_unanswered > 0#u8 then
        max64Val by_idle (core.num.U64.saturating_add c.keep_alive_from (connRtoU64 c))
      else by_idle

theorem user_timeout_deadline_general_spec (c : conn.Conn B E) :
    alive.Conn.user_timeout_deadline iR iM eR eM c = ok (userTimeoutVal c) := by
  unfold alive.Conn.user_timeout_deadline userTimeoutVal
  cases hst : c.state <;> cases hp : c.probe_answered <;>
    simp [hst, hp, lift, rto_ms_spec, max64_spec] <;> split_ifs <;> rfl

private theorem connRtoU64_val_local (c : conn.Conn B E) :
    (connRtoU64 c).val = min c.rtt.rto.val seq.FAR.val := by
  unfold connRtoU64
  have hfar : seq.FAR.val = 18446744073709551615 := by
    simp [seq.FAR, core.num.U64.MAX, U64.rMax]
  have hcast_far : (UScalar.cast .U128 seq.FAR).val = seq.FAR.val := by
    rw [UScalar.cast_val_eq]; simp [UScalarTy.numBits, hfar]
  by_cases hgt : c.rtt.rto > UScalar.cast .U128 seq.FAR
  · have hgtv : seq.FAR.val < c.rtt.rto.val := by
      have : (UScalar.cast .U128 seq.FAR).val < c.rtt.rto.val := hgt; omega
    simp only [hgt, ↓reduceIte]; omega
  · have hlev : c.rtt.rto.val ≤ seq.FAR.val := by
      have : ¬ ((UScalar.cast .U128 seq.FAR).val < c.rtt.rto.val) := hgt; omega
    simp only [hgt, ↓reduceIte]
    rw [UScalar.cast_val_eq]
    have h64 : 2 ^ UScalarTy.U64.numBits = 18446744073709551616 := by simp [UScalarTy.numBits]
    rw [h64, Nat.mod_eq_of_lt (by omega)]; omega

theorem keepAliveVal_val_eq_keepAliveDeadline (c : conn.Conn B E) :
    (keepAliveVal c).val = keepAliveDeadline c := by
  have hfar : seq.FAR.val = 18446744073709551615 := by
    simp [seq.FAR, core.num.U64.MAX, U64.rMax]
  have hmax : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
    rw [UScalar.max_def]; simp [UScalarTy.numBits]
  have hsat : ∀ a b : U64, (core.num.U64.saturating_add a b).val = min (a.val + b.val) seq.FAR.val := fun a b => by
    rw [core.num.U64.saturating_add_val_eq, hmax, hfar]; omega
  have hmax64 : ∀ a b : U64, (max64Val a b).val = max a.val b.val := fun a b => by
    unfold max64Val
    by_cases h : a < b
    · have hv : a.val < b.val := h; simp only [h, ↓reduceIte]; omega
    · have hv : ¬ (a.val < b.val) := h; simp only [h, ↓reduceIte]; omega
  unfold keepAliveVal keepAliveDeadline
  have hbranch :
      (if (c.keep_alive_ms = seq.FAR) || (c.send.max != c.send.una) then seq.FAR
       else
         let by_idle := core.num.U64.saturating_add c.keep_alive_from c.keep_alive_ms
         if c.probes_unanswered > 0#u8 then
           max64Val by_idle (core.num.U64.saturating_add c.keep_alive_from (connRtoU64 c))
         else by_idle).val =
      if c.keep_alive_ms = seq.FAR ∨ c.send.max ≠ c.send.una then seq.FAR.val
      else
        let byIdle := min (c.keep_alive_from.val + c.keep_alive_ms.val) seq.FAR.val
        if 0 < c.probes_unanswered.val then
          max byIdle (min (c.keep_alive_from.val + min c.rtt.rto.val seq.FAR.val) seq.FAR.val)
        else byIdle := by
    by_cases hms : c.keep_alive_ms = seq.FAR
    · simp [hms]
    · by_cases hmx : c.send.max = c.send.una
      · simp only [hms, hmx, decide_false, Bool.false_or, bne_self_eq_false, Bool.false_eq_true,
          ↓reduceIte, ne_eq, not_true_eq_false, false_or, or_self]
        by_cases hpr : c.probes_unanswered > 0#u8
        · have hprv : 0 < c.probes_unanswered.val := hpr
          simp only [hpr, hprv, ↓reduceIte, hmax64, hsat, connRtoU64_val_local]
        · have hprv : ¬ (0 < c.probes_unanswered.val) := hpr
          simp only [hpr, hprv, ↓reduceIte, hsat]
      · simp [hms, hmx]
  cases hko : c.keep_alive_owed <;> cases hst : c.state <;>
    simp only [Bool.not_true, Bool.not_false, Bool.or_true, Bool.or_false,
      Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, true_or, or_true, false_or, or_false]
  all_goals first | rfl | exact hbranch

theorem userTimeoutVal_val_eq_userTimeoutDeadline (c : conn.Conn B E)
    (hiss_le : c.send.iss.val ≤ c.send.una.val) :
    (userTimeoutVal c).val = userTimeoutDeadline c := by
  have hfar : seq.FAR.val = 18446744073709551615 := by
    simp [seq.FAR, core.num.U64.MAX, U64.rMax]
  have hmax : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
    rw [UScalar.max_def]; simp [UScalarTy.numBits]
  have hsat : ∀ a b : U64, (core.num.U64.saturating_add a b).val = min (a.val + b.val) seq.FAR.val := fun a b => by
    rw [core.num.U64.saturating_add_val_eq, hmax, hfar]; omega
  have hmax64 : ∀ a b : U64, (max64Val a b).val = max a.val b.val := fun a b => by
    unfold max64Val
    by_cases h : a < b
    · have hv : a.val < b.val := h; simp only [h, ↓reduceIte]; omega
    · have hv : ¬ (a.val < b.val) := h; simp only [h, ↓reduceIte]; omega
  unfold userTimeoutVal userTimeoutDeadline
  by_cases hms : c.user_timeout_ms = seq.FAR
  · simp [hms]
  · simp only [hms, ↓reduceIte, false_or]
    have hbranch :
        (if c.send.max > c.send.una then core.num.U64.saturating_add c.outstanding_since c.user_timeout_ms
         else if (c.keep_alive_ms != seq.FAR) && (c.probes_unanswered >= 2#u8) then
           max64Val (core.num.U64.saturating_add c.last_heard c.user_timeout_ms)
             (core.num.U64.saturating_add c.keep_alive_from (connRtoU64 c))
         else seq.FAR).val =
        if c.send.una.val < c.send.max.val then
          min (c.outstanding_since.val + c.user_timeout_ms.val) seq.FAR.val
        else if c.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ c.probes_unanswered.val then
          max (min (c.last_heard.val + c.user_timeout_ms.val) seq.FAR.val)
            (min (c.keep_alive_from.val + min c.rtt.rto.val seq.FAR.val) seq.FAR.val)
        else seq.FAR.val := by
      by_cases hgt : c.send.max > c.send.una
      · have hgtv : c.send.una.val < c.send.max.val := hgt
        simp only [hgt, hgtv, ↓reduceIte, hsat]
      · have hngtv : ¬ (c.send.una.val < c.send.max.val) := hgt
        simp only [hgt, hngtv, ↓reduceIte]
        by_cases hka : c.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ c.probes_unanswered.val
        · have hkab : ((c.keep_alive_ms != seq.FAR) && (c.probes_unanswered >= 2#u8)) = true := by
            simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
            exact ⟨hka.1, hka.2⟩
          simp only [hkab, ↓reduceIte]; split_ifs
          rw [hmax64, hsat, hsat, connRtoU64_val_local]
        · have hkab : ((c.keep_alive_ms != seq.FAR) && (c.probes_unanswered >= 2#u8)) = false := by
            cases hb : ((c.keep_alive_ms != seq.FAR) && (c.probes_unanswered >= 2#u8))
            · rfl
            · simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hb
              exact absurd ⟨hb.1, hb.2⟩ hka
          simp only [hkab, Bool.false_eq_true, ↓reduceIte]; split_ifs; rfl
    cases hst : c.state <;> cases hp : c.probe_answered <;>
      simp only [Bool.false_eq_true, Bool.and_false, Bool.and_true, Bool.not_true, Bool.not_false,
        ↓reduceIte, false_and, and_false, and_true]
    all_goals try exact hbranch
    all_goals (
      by_cases hw : c.send.window = 0#u64 <;> by_cases hsy : c.send.una = c.send.iss
      · have hgt : ¬ (c.send.una > c.send.iss) := by
          rw [hsy]; intro h; have : c.send.iss.val < c.send.iss.val := h; omega
        have hbeq : (c.send.una == c.send.iss) = true := beq_iff_eq.mpr hsy
        simp only [hw, hgt, hbeq, decide_true, decide_false, Bool.not_true,
          Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        exact hbranch
      · by_cases hgt : c.send.una > c.send.iss
        · have hbeq : (c.send.una == c.send.iss) = false := beq_false_of_ne hsy
          simp [hw, hgt, hbeq]
        · exfalso
          have h1 : ¬ (c.send.iss.val < c.send.una.val) := hgt
          have h2 : c.send.una.val ≠ c.send.iss.val := fun h => hsy (UScalar.eq_of_val_eq h)
          omega
      · simp only [hw, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact hbranch
      · simp only [hw, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact hbranch)

theorem arm_idle_general_spec (c : conn.Conn B E) :
    ∃ idl w : U64,
      alive.Conn.arm_idle iR iM eR eM c =
        ok { c with
          timers := { c.timers with idle := idl, wake := w },
          keep_alive_at := keepAliveVal c,
          user_timeout_at := userTimeoutVal c } ∧
      idl.val = min (keepAliveVal c).val (userTimeoutVal c).val ∧
      w.val = min c.timers.retransmit.val
        (min c.timers.ack.val
          (min c.timers.time_wait.val
            (min c.timers.persist.val idl.val))) := by
  obtain ⟨idl, hidl, hidlv⟩ := min64_spec (keepAliveVal c) (userTimeoutVal c)
  obtain ⟨w, hw, hwv⟩ := timers_settle_spec { c.timers with idle := idl }
  refine ⟨idl, w, ?_, hidlv, hwv⟩
  have hst_eta : ∀ st, c.state = st → ({ c with state := st } : conn.Conn B E) = c := fun _ h => by rw [← h]
  have hst_ka : ∀ st ka, c.state = st →
      ({ c with state := st, keep_alive_at := ka } : conn.Conn B E) = { c with keep_alive_at := ka } :=
    fun _ _ h => by rw [← h]
  have hst_end : ∀ st tm ka ut, c.state = st →
      ({ c with state := st, timers := tm, keep_alive_at := ka, user_timeout_at := ut } : conn.Conn B E) =
      { c with timers := tm, keep_alive_at := ka, user_timeout_at := ut } :=
    fun _ _ _ _ h => by rw [← h]
  have hut_any : ∀ ka, userTimeoutVal { c with keep_alive_at := ka } = userTimeoutVal c := fun _ => by
    simp [userTimeoutVal, connRtoU64]
  have htail : ∀ (st : conn.State) (ka : U64), c.state = st → ka = keepAliveVal c →
      (do
        let i ← alive.Conn.user_timeout_deadline iR iM eR eM { c with state := st, keep_alive_at := ka }
        let i1 ← seq.min64 ka i
        let t ← conn.Timers.settle { c.timers with idle := i1 }
        ok { c with state := st, timers := t, keep_alive_at := ka, user_timeout_at := i }) =
      ok { c with
        timers := { c.timers with idle := idl, wake := w },
        keep_alive_at := keepAliveVal c,
        user_timeout_at := userTimeoutVal c } := by
    intro st ka hst hka
    rw [hst_ka st ka hst, user_timeout_deadline_general_spec, hut_any, bind_ok,
      hka, hidl, bind_ok, hw, bind_ok, hst_end st _ _ _ hst]
  have hka_val : ∀ (st : conn.State) (inelig : Bool), c.state = st →
      inelig = !(match c.state with | .Established | .FinWait2 | .CloseWait => true | _ => false) →
      (if ((c.keep_alive_ms = seq.FAR) || inelig) || (c.send.max != c.send.una) then ok seq.FAR
       else do
         let by_idle ← lift (core.num.U64.saturating_add c.keep_alive_from c.keep_alive_ms)
         if c.probes_unanswered > 0#u8 then
           let i ← conn.Conn.rto_ms iR iM eR eM { c with state := st }
           let i1 ← lift (core.num.U64.saturating_add c.keep_alive_from i)
           seq.max64 by_idle i1
         else ok by_idle) =
      ok (if (c.keep_alive_ms = seq.FAR) || inelig || (c.send.max != c.send.una) then seq.FAR
          else
            let by_idle := core.num.U64.saturating_add c.keep_alive_from c.keep_alive_ms
            if c.probes_unanswered > 0#u8 then
              max64Val by_idle (core.num.U64.saturating_add c.keep_alive_from (connRtoU64 c))
            else by_idle) := by
    intro st inelig hst _
    by_cases hcond : ((c.keep_alive_ms = seq.FAR) || inelig || (c.send.max != c.send.una)) = true
    · simp only [hcond, ↓reduceIte]
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte, lift, bind_ok]
      by_cases hp : c.probes_unanswered > 0#u8
      · simp only [hp, ↓reduceIte, hst_eta _ hst, rto_ms_spec, bind_ok, lift, max64_spec]
      · simp only [hp, ↓reduceIte]
  unfold alive.Conn.arm_idle
  split <;> (
    rename_i hst
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, not_true_eq_false,
      not_false_eq_true, decide_true, decide_false]
    rw [hka_val _ _ hst (by simp [hst]), bind_ok]
    split <;> (
      rename_i hko
      simp only [bind_ok, ↓reduceIte, Bool.false_eq_true]
      apply htail _ _ hst
      unfold keepAliveVal
      simp only [hko, hst, Bool.not_true, Bool.not_false]))

theorem arm_idle_echo {c row : conn.Conn B E}
    (run : alive.Conn.arm_idle iR iM eR eM c = ok row)
    (echo : EchoRow c) : EchoRow row := by
  obtain ⟨_, _, actual, _⟩ := arm_idle_general_spec iR iM eR eM c
  rw [Result.ok_injective (run.symm.trans actual)]
  exact echo

theorem heard_echo {c row : conn.Conn B E} {now : U64}
    (run : alive.Conn.heard iR iM eR eM c now = ok row)
    (echo : EchoRow c) : EchoRow row := by
  unfold alive.Conn.heard at run
  obtain ⟨_, _, run⟩ := TcpLayerScoreboard.bind_ok_inv run
  split at run
  · exact arm_idle_echo iR iM eR eM run echo
  · rw [← Result.ok_injective run]
    exact echo

theorem note_timestamp_echo {c row : conn.Conn B E} {seg : arrive.Seg}
    (run : arrive.Conn.note_timestamp iR iM eR eM c seg = ok row)
    (echo : EchoRow c) : EchoRow row := by
  unfold arrive.Conn.note_timestamp at run
  cases stamps : seg.stamps with
  | none =>
    rw [stamps] at run
    rw [← Result.ok_injective run]
    exact echo
  | some stampsValue =>
    rcases stampsValue with ⟨_, _⟩
    rw [stamps] at run
    obtain ⟨_, _, run⟩ := TcpLayerScoreboard.bind_ok_inv run
    split at run
    · obtain ⟨_, _, run⟩ := TcpLayerScoreboard.bind_ok_inv run
      split at run
      · rw [← Result.ok_injective run]
        exact echo
      · obtain ⟨_, _, run⟩ := TcpLayerScoreboard.bind_ok_inv run
        obtain ⟨_, _, run⟩ := TcpLayerScoreboard.bind_ok_inv run
        split at run <;> rw [← Result.ok_injective run] <;> exact echo
    · rw [← Result.ok_injective run]
      exact echo

/-! ## `enter_time_wait_spec` -/

theorem enter_time_wait_spec (c : conn.Conn B E) (now : U64) :
    ∃ tm : conn.Timers,
      conn.Conn.enter_time_wait iR iM eR eM c now =
        ok { c with
          state := conn.State.TimeWait,
          changed := true,
          timers := tm,
          keep_alive_at := seq.FAR,
          user_timeout_at := seq.FAR,
          reopen := { c.reopen with tw_at_far := decide (now.val + 2 * TcpProtoSpec.mslMs = seq.FAR.val) } } ∧
      tm.retransmit = seq.FAR ∧ tm.ack = seq.FAR ∧ tm.persist = seq.FAR ∧ tm.idle = seq.FAR ∧
      tm.time_wait.val = min (now.val + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
      tm.wake = tm.time_wait := by
  unfold conn.Conn.enter_time_wait
  have h2msl : (2#u64 * conn.MSL_MS) = ok 240000#u64 := by unfold conn.MSL_MS; rfl
  have hfar : seq.FAR.val = 18446744073709551615 := by
    simp [seq.FAR, core.num.U64.MAX, U64.rMax]
  have hsub : seq.FAR - 240000#u64 = ok 18446744073709311615#u64 := by
    have : seq.FAR = 18446744073709551615#u64 := UScalar.eq_of_val_eq hfar
    rw [this]; rfl
  let i1 := core.num.U64.saturating_add now 240000#u64
  have hi1v : i1.val = min (now.val + 2 * TcpProtoSpec.mslMs) seq.FAR.val := by
    have hmax : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
      rw [UScalar.max_def]; simp [UScalarTy.numBits]
    have hsat : i1.val = min 18446744073709551615 (now.val + 240000) := by
      dsimp only [i1]; rw [core.num.U64.saturating_add_val_eq, hmax]; rfl
    have hmsl : TcpProtoSpec.mslMs = 120000 := rfl
    rw [hsat, hmsl, hfar]; omega
  obtain ⟨w, hw, hwv⟩ := timers_settle_spec { conn.Timers.NONE with time_wait := i1 }
  have hw_eq : w = i1 := by
    apply UScalar.eq_of_val_eq
    have hi1_le : i1.val ≤ seq.FAR.val := by
      have hb := i1.hBounds; change i1.val < 2 ^ 64 at hb; omega
    simp only [conn.Timers.NONE] at hwv
    omega
  subst hw_eq
  have htw_far : decide (now = 18446744073709311615#u64) =
      decide (now.val + 2 * TcpProtoSpec.mslMs = seq.FAR.val) := by
    have hmsl : TcpProtoSpec.mslMs = 120000 := rfl
    simp only [decide_eq_decide]
    constructor
    · intro h; subst h; rw [hmsl, hfar]; rfl
    · intro h; apply UScalar.eq_of_val_eq; rw [hmsl, hfar] at h; change now.val = 18446744073709311615; omega
  refine ⟨{ conn.Timers.NONE with time_wait := i1, wake := i1 }, ?_,
    by simp [conn.Timers.NONE], by simp [conn.Timers.NONE], by simp [conn.Timers.NONE],
    by simp [conn.Timers.NONE], hi1v, rfl⟩
  simp only [h2msl, bind_ok, lift, hsub, hw, htw_far, i1]

theorem enter_time_wait_echo_negotiated {c row : conn.Conn B E} {now : U64}
    (run : conn.Conn.enter_time_wait iR iM eR eM c now = ok row)
    (echo : EchoRow c) : EchoRow row := by
  obtain ⟨_, selected, _⟩ := enter_time_wait_spec iR iM eR eM c now
  have same := Result.ok_injective (run.symm.trans selected)
  rw [same]
  exact echo

theorem restore_time_wait_echo_negotiated {c row : conn.Conn B E}
    (run : arrive.Conn.restore_time_wait iR iM eR eM c = ok row)
    (echo : EchoNegotiated c.reopen.saved.agreed c.reopen.saved.ecn) :
    EchoRow row := by
  obtain ⟨_, _, _, actual, clearSaved, selected, _, _, restored⟩ :=
    TcpLayerTopTimersTickRto.restore_time_wait_spec iR iM eR eM c
  have same : row = actual := Result.ok_injective (run.symm.trans selected)
  rw [same, restored]
  exact ⟨echo, saved_none_echo clearSaved⟩

/-! ## `can_reopen_time_wait_spec` -/

/-- Pure Boolean predicate matching `arrive.Conn.can_reopen_time_wait`: a
TIME-WAIT row with no ACK owed or scheduled, nothing unread, room in the
sequence space, and a bare `<SYN>` past the old connection (RFC 6191). -/
def canReopenTw (c : conn.Conn B E) (seg : arrive.Seg) : Bool :=
  (match c.state with | .TimeWait => true | _ => false) &&
  !c.ack_owed && decide (c.timers.ack.val = seq.FAR.val) &&
  decide (c.recv.buffer.len = 0#usize) &&
  decide (c.send.max.val < seq.LIMIT.val - 2 ^ 33) &&
  ((seg.flags &&& arrive.SYN) != 0#u8) &&
  !((seg.flags &&& arrive.ACK) != 0#u8) &&
  !((seg.flags &&& arrive.RST) != 0#u8) &&
  !((seg.flags &&& arrive.FIN) != 0#u8) &&
  let seqGt := TcpProtoSpec.lt32
    (UInt32.ofNat (c.recv.next.val % 4294967296) - 1)
    (UInt32.ofNat seg.seq.val)
  match c.agreed.stamps with
  | .On =>
    match seg.stamps with
    | none => seqGt
    | some (tsval, _) =>
      seqGt &&
        (TcpProtoSpec.lt32 (UInt32.ofNat c.ts_recent.val) (UInt32.ofNat tsval.val) ||
          decide (tsval = c.ts_recent))
  | .Off => seqGt

theorem can_reopen_time_wait_spec (c : conn.Conn B E) (seg : arrive.Seg) :
    arrive.Conn.can_reopen_time_wait iR iM eR eM c seg = ok (canReopenTw c seg) := by
  unfold arrive.Conn.can_reopen_time_wait canReopenTw
  by_cases hak : c.ack_owed = true ∨ ¬ (c.timers.ack.val = seq.FAR.val)
  · rcases hak with h | h <;> cases hst : c.state <;> simp [hst, h]
  have h1 : c.ack_owed = false := by
    cases h : c.ack_owed
    · rfl
    · exact absurd (Or.inl h) hak
  have h2 : c.timers.ack.val = seq.FAR.val := by
    by_contra h'
    exact hak (Or.inr h')
  cases hst : c.state <;> simp [hst, h1, h2]
  by_cases hbuf : 0 < c.recv.buffer.len.val
  · have hbuf0 : ¬ (c.recv.buffer.len = 0#usize) := by
      intro heq; rw [heq] at hbuf; exact absurd hbuf (by decide)
    simp only [hbuf, ↓reduceIte, hbuf0, decide_false, Bool.false_and]
  · have hbuf0 : c.recv.buffer.len = 0#usize := by
      apply UScalar.eq_of_val_eq
      change c.recv.buffer.len.val = 0; omega
    simp only [hbuf, ↓reduceIte]
    simp only [hbuf0, decide_true, Bool.true_and]
    have hsh : (1#u64 <<< 33#i32) = ok 8589934592#u64 := rfl
    have hlim : seq.LIMIT = 4611686018427387904#u64 := by unfold seq.LIMIT; rfl
    have hsub : (seq.LIMIT - 8589934592#u64) = ok 4611686009837453312#u64 := by rw [hlim]; rfl
    simp only [hsh, bind_ok, hsub]
    by_cases hmax : (4611686009837453312#u64).val ≤ c.send.max.val
    · have hmax' : ¬ (c.send.max.val < seq.LIMIT.val - 8589934592) := by
        rw [hlim]; change ¬ (c.send.max.val < 4611686018427387904 - 8589934592)
        change 4611686009837453312 ≤ c.send.max.val at hmax; omega
      simp only [hmax, hmax', ↓reduceIte, decide_false, Bool.false_and]
    · have hmax' : c.send.max.val < seq.LIMIT.val - 8589934592 := by
        rw [hlim]; change c.send.max.val < 4611686018427387904 - 8589934592
        change ¬ (4611686009837453312 ≤ c.send.max.val) at hmax; omega
      have hmax_ge : ¬ (c.send.max ≥ 4611686009837453312#u64) := hmax
      simp only [hmax, hmax_ge, hmax', ↓reduceIte, decide_true, Bool.true_and, arrive_has_spec, bind_ok]
      cases hs : ((seg.flags &&& arrive.SYN) != 0#u8) <;>
        cases ha : ((seg.flags &&& arrive.ACK) != 0#u8) <;>
        cases hr : ((seg.flags &&& arrive.RST) != 0#u8) <;>
        cases hf : ((seg.flags &&& arrive.FIN) != 0#u8) <;>
        simp [hs, ha, hr, hf]
      obtain ⟨w, hw, hwv⟩ := TcpLayerArrive.wire_val c.recv.next
      have hw1 : UInt32.ofNat (core.num.U32.wrapping_sub w 1#u32).val =
          UInt32.ofNat (c.recv.next.val % 4294967296) - 1 := by
        have h32 : UScalar.size UScalarTy.U32 = 4294967296 := by
          rw [UScalar.size_def, UScalarTy.U32_numBits_eq]; rfl
        have hdv : (core.num.U32.wrapping_sub w 1#u32).val = (w.val + 4294967295) % 4294967296 := by
          rw [core.num.U32.wrapping_sub_val_eq, h32]
          have h1 : (1#u32).val = 1 := rfl
          rw [h1]
        have hwlt : w.val < 4294967296 := by
          have hb := w.hBounds; change w.val < 2 ^ 32 at hb; omega
        have hsub' : (UInt32.ofNat (core.num.U32.wrapping_sub w 1#u32).val).toNat =
            (UInt32.ofNat (c.recv.next.val % 4294967296) - 1).toNat := by
          have hsz : UInt32.size = 4294967296 := rfl
          rw [UInt32.toNat_ofNat_of_lt' (by rw [hdv, hsz]; omega), hdv,
            UInt32.toNat_sub, ← hwv, UInt32.toNat_ofNat_of_lt' (by rw [hsz]; exact hwlt)]
          change (w.val + 4294967295) % 4294967296 = (2 ^ 32 - 1 + w.val) % 2 ^ 32
          omega
        exact UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hsub')
      rw [hw, bind_ok, lift, bind_ok, seq_lt32_spec, hw1, bind_ok]
      cases hstmp : c.agreed.stamps with
      | Off =>
        simp only [hstmp, bind_ok, Bool.false_eq_true, ↓reduceIte]
      | On =>
        simp only [hstmp, bind_ok, ↓reduceIte]
        cases hss : seg.stamps with
        | none => rfl
        | some p =>
          rcases p with ⟨tsval, tse⟩
          simp only [uncurry_apply_pair, seq_lt32_spec, bind_ok]

/-! ## `time_wait_again_spec` -/

theorem time_wait_again_spec (c : conn.Conn B E) (flags : U8) (sequence : U32) (text : Usize)
    (hrx_lim : c.recv.next.val < seq.LIMIT.val) (htext : text.val ≤ 65535) :
    ∃ c', arrive.Conn.time_wait_again iR iM eR eM c flags sequence text = ok c' ∧
      let fires := c.state = conn.State.TimeWait ∧
        ((flags &&& arrive.FIN) != 0#u8) = true ∧
        ((flags &&& arrive.SYN) != 0#u8) = false ∧
        c.recv.fin = true ∧
        ∃ lifted : U64, seq.lift_seq c.recv.next sequence = ok lifted ∧
          lifted.val + text.val + 1 = c.recv.next.val
      (fires → ∃ tm : conn.Timers,
        c' = { c with
          state := conn.State.TimeWait, changed := true, timers := tm,
          keep_alive_at := seq.FAR, user_timeout_at := seq.FAR,
          reopen := { c.reopen with tw_at_far := decide (c.now.val + 2 * TcpProtoSpec.mslMs = seq.FAR.val) } } ∧
        tm.retransmit = seq.FAR ∧ tm.ack = seq.FAR ∧ tm.persist = seq.FAR ∧ tm.idle = seq.FAR ∧
        tm.time_wait.val = min (c.now.val + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
        tm.wake = tm.time_wait) ∧
      (¬ fires → c' = c) := by
  unfold arrive.Conn.time_wait_again
  simp only [arrive_has_spec, bind_ok]
  cases hst : c.state with
  | TimeWait =>
    have heta : { c with state := conn.State.TimeWait } = c := by rw [← hst]
    simp only [hst, Bool.true_and, bind_ok]
    cases hf : ((flags &&& arrive.FIN) != 0#u8) <;> cases hs : ((flags &&& arrive.SYN) != 0#u8) <;>
      cases hrf : c.recv.fin
    · exact ⟨c, by simp [hf, hs, hrf, heta], fun h => by simp [hf, hs, hrf] at h, fun _ => rfl⟩
    · exact ⟨c, by simp [hf, hs, hrf, heta], fun h => by simp [hf, hs, hrf] at h, fun _ => rfl⟩
    · exact ⟨c, by simp [hf, hs, hrf, heta], fun h => by simp [hf, hs, hrf] at h, fun _ => rfl⟩
    · exact ⟨c, by simp [hf, hs, hrf, heta], fun h => by simp [hf, hs, hrf] at h, fun _ => rfl⟩
    · exact ⟨c, by simp [hf, hs, hrf, heta], fun h => by simp [hf, hs, hrf] at h, fun _ => rfl⟩
    · -- Only firing-eligible case: `TimeWait`, `FIN = true`, `SYN = false`, `recv.fin = true`
      simp only [hf, hs, hrf, Bool.not_false, Bool.and_self, ↓reduceIte, lift]
      have hlim : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
      have h64 : UScalar.size UScalarTy.U64 = 18446744073709551616 := by
        rw [UScalar.size_def]; simp [UScalarTy.numBits]
      have hmax : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
        rw [UScalar.max_def]; simp [UScalarTy.numBits]
      obtain ⟨lifted, hlift, hlv⟩ := ok_of_spec (lift_seq_spec c.recv.next sequence (by omega))
      have hlift_le : lifted.val ≤ c.recv.next.val + 2 ^ 31 := by
        rw [hlv]; unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist
        have : (sequence.val + 2 ^ 32 - c.recv.next.val % 2 ^ 32) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
        split_ifs <;> omega
      have hcast_v : (UScalar.cast .U64 text).val = text.val := by
        rw [UScalar.cast_val_eq]; simp [UScalarTy.numBits]; omega
      have h1v : (1#u64).val = 1 := rfl
      obtain ⟨fin_at, hfa, hfav⟩ := ok_of_spec
        (UScalar.add_spec (x := lifted) (y := UScalar.cast .U64 text) (by rw [hmax, hcast_v]; omega))
      obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec
        (UScalar.add_spec (x := fin_at) (y := 1#u64) (by rw [hmax, hfav, h1v]; omega))
      by_cases heq : i2 = c.recv.next
      · obtain ⟨tm, htw, h1, h2, h3, h4, h5, h6⟩ := enter_time_wait_spec iR iM eR eM c c.now
        refine ⟨_, ?_, (fun _ => ⟨tm, rfl, h1, h2, h3, h4, h5, h6⟩), fun hnot => ?_⟩
        · simp only [uncurry_apply_pair, Bool.true_and, Bool.false_eq_true, not_false_eq_true, decide_true,
            ↓reduceIte, hlift, bind_ok, hfa, hi2, heq]
          rw [heta, htw]
        · exfalso; apply hnot
          exact ⟨trivial, trivial, trivial, trivial, lifted, hlift, by have := congrArg UScalar.val heq; omega⟩
      · refine ⟨c, ?_, fun hfires => ?_, fun _ => rfl⟩
        · simp only [uncurry_apply_pair, Bool.true_and, Bool.false_eq_true, not_false_eq_true, decide_true,
            ↓reduceIte, hlift, bind_ok, hfa, hi2, heq]
          rw [heta]
        · exfalso
          obtain ⟨_, _, _, _, l', hl', hsum⟩ := hfires
          rw [hlift] at hl'; obtain rfl := Result.ok_injective hl'
          exact heq (UScalar.eq_of_val_eq (by omega))
    · exact ⟨c, by simp [hf, hs, hrf, heta], fun h => by simp [hf, hs, hrf] at h, fun _ => rfl⟩
    · exact ⟨c, by simp [hf, hs, hrf, heta], fun h => by simp [hf, hs, hrf] at h, fun _ => rfl⟩
  | Closed | Listen | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck =>
    refine ⟨c, ?_, (fun h => by cases h.1), (fun _ => rfl)⟩
    simp [hst]; rw [← hst]

/-! ## `after_ack_spec` -/

theorem after_ack_spec (c : conn.Conn B E) :
    ∃ step c', arrive.Conn.after_ack iR iM eR eM c = ok (step, c') ∧
      let finAcked := match c.send.fin with | .Sent at' => c.send.una.val > at'.val | _ => false
      (¬ finAcked → step = .Go ∧ c' = c) ∧
      (finAcked →
        (c.state = .FinWait1 → step = .Go ∧
          (c.idle = .Off → c' = { c with state := .FinWait2, changed := true }) ∧
          (c.idle = .On → ∃ idl w : U64,
            c' = { c with
              state := .FinWait2, changed := true,
              timers := { c.timers with idle := idl, wake := w },
              keep_alive_at := keepAliveVal { c with state := .FinWait2 },
              user_timeout_at := userTimeoutVal { c with state := .FinWait2 } } ∧
            idl.val = min (keepAliveVal { c with state := .FinWait2 }).val
              (userTimeoutVal { c with state := .FinWait2 }).val ∧
            w.val = min c.timers.retransmit.val
              (min c.timers.ack.val (min c.timers.time_wait.val (min c.timers.persist.val idl.val))))) ∧
        (c.state = .Closing → step = .Go ∧
          ∃ tm : conn.Timers,
            c' = { c with
              state := .TimeWait, changed := true, timers := tm,
              keep_alive_at := seq.FAR, user_timeout_at := seq.FAR,
              reopen := { c.reopen with tw_at_far := decide (c.now.val + 2 * TcpProtoSpec.mslMs = seq.FAR.val) } } ∧
            tm.retransmit = seq.FAR ∧ tm.ack = seq.FAR ∧ tm.persist = seq.FAR ∧ tm.idle = seq.FAR ∧
            tm.time_wait.val = min (c.now.val + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
            tm.wake = tm.time_wait) ∧
        (c.state = .LastAck → step = .Drop ∧
          c' = { c with
            state := .Closed, owes := resetOwes c.reset, ack_owed := false, changed := true,
            cold_mask := c.cold_mask &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW), timers := conn.Timers.NONE,
            send := { c.send with fin := .None },
            keep_alive_at := seq.FAR, user_timeout_at := seq.FAR,
            keep_alive_owed := conn.KeepAlive.No,
            reopen := reopenStateNoneVal,
            reports := { c.reports with close := .Normal, pending := true } }) ∧
        (c.state ≠ .FinWait1 → c.state ≠ .Closing → c.state ≠ .LastAck → step = .Go ∧ c' = c)) := by
  unfold arrive.Conn.after_ack
  split
  · rename_i hfin
    have heta : ({ c with send := { c.send with fin := conn.Fin.None } } : conn.Conn B E) = c := by rw [← hfin]
    refine ⟨.Go, c, ?_, fun _ => ⟨rfl, rfl⟩, fun h => by simp [hfin] at h⟩
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, heta]
  · rename_i hfin
    have heta : ({ c with send := { c.send with fin := conn.Fin.Queued } } : conn.Conn B E) = c := by rw [← hfin]
    refine ⟨.Go, c, ?_, fun _ => ⟨rfl, rfl⟩, fun h => by simp [hfin] at h⟩
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, heta]
  · rename_i at' hfin
    simp only [bind_ok, uncurry_apply_pair]
    by_cases hgt : c.send.una > at'
    · have hgtv : c.send.una.val > at'.val := hgt
      simp only [hgt, decide_true, ↓reduceIte]
      split
      · rename_i hst
        exact ⟨.Go, c, rfl, (fun h => absurd hgtv (by simpa [hfin] using h)),
          (fun _ => ⟨(fun h => by rw [hst] at h; cases h), (fun h => by rw [hst] at h; cases h),
            (fun h => by rw [hst] at h; cases h), (fun _ _ _ => ⟨rfl, rfl⟩)⟩)⟩
      · rename_i hst
        exact ⟨.Go, c, rfl, (fun h => absurd hgtv (by simpa [hfin] using h)),
          (fun _ => ⟨(fun h => by rw [hst] at h; cases h), (fun h => by rw [hst] at h; cases h),
            (fun h => by rw [hst] at h; cases h), (fun _ _ _ => ⟨rfl, rfl⟩)⟩)⟩
      · rename_i hst
        exact ⟨.Go, c, rfl, (fun h => absurd hgtv (by simpa [hfin] using h)),
          (fun _ => ⟨(fun h => by rw [hst] at h; cases h), (fun h => by rw [hst] at h; cases h),
            (fun h => by rw [hst] at h; cases h), (fun _ _ _ => ⟨rfl, rfl⟩)⟩)⟩
      · rename_i hst
        exact ⟨.Go, c, rfl, (fun h => absurd hgtv (by simpa [hfin] using h)),
          (fun _ => ⟨(fun h => by rw [hst] at h; cases h), (fun h => by rw [hst] at h; cases h),
            (fun h => by rw [hst] at h; cases h), (fun _ _ _ => ⟨rfl, rfl⟩)⟩)⟩
      · rename_i hst
        exact ⟨.Go, c, rfl, (fun h => absurd hgtv (by simpa [hfin] using h)),
          (fun _ => ⟨(fun h => by rw [hst] at h; cases h), (fun h => by rw [hst] at h; cases h),
            (fun h => by rw [hst] at h; cases h), (fun _ _ _ => ⟨rfl, rfl⟩)⟩)⟩
      · rename_i hst
        rcases (by cases c.idle <;> simp : c.idle = .Off ∨ c.idle = .On) with hid | hid
        · refine ⟨.Go, { c with state := .FinWait2, changed := true }, ?_,
            (fun h => absurd hgtv (by simpa [hfin] using h)),
            (fun _ => ⟨(fun _ => ⟨rfl, (fun _ => rfl), (fun h => by rw [hid] at h; cases h)⟩),
              (fun h => by rw [hst] at h; cases h), (fun h => by rw [hst] at h; cases h),
              (fun h _ _ => absurd hst h)⟩)⟩
          rw [idle_on_spec]; simp only [hid, bind_ok, Bool.false_eq_true, ↓reduceIte]
        · obtain ⟨idl, w, harm, hidlv, hwv⟩ :=
            arm_idle_general_spec iR iM eR eM { c with state := .FinWait2 }
          refine ⟨.Go, _, ?_,
            (fun h => absurd hgtv (by simpa [hfin] using h)),
            (fun _ => ⟨(fun _ => ⟨rfl, (fun h => by rw [hid] at h; cases h), (fun _ => ⟨idl, w, rfl, hidlv, hwv⟩)⟩),
              (fun h => by rw [hst] at h; cases h), (fun h => by rw [hst] at h; cases h),
              (fun h _ _ => absurd hst h)⟩)⟩
          rw [idle_on_spec]
          have hm_on : (match c.idle with | conn.Idle.Off => false | conn.Idle.On => true) = true := by
            rw [hid]
          rw [hm_on, bind_ok]; simp only [↓reduceIte]
          rw [harm, bind_ok]
      · rename_i hst
        exact ⟨.Go, c, rfl, (fun h => absurd hgtv (by simpa [hfin] using h)),
          (fun _ => ⟨(fun h => by rw [hst] at h; cases h), (fun h => by rw [hst] at h; cases h),
            (fun h => by rw [hst] at h; cases h), (fun _ _ _ => ⟨rfl, rfl⟩)⟩)⟩
      · rename_i hst
        exact ⟨.Go, c, rfl, (fun h => absurd hgtv (by simpa [hfin] using h)),
          (fun _ => ⟨(fun h => by rw [hst] at h; cases h), (fun h => by rw [hst] at h; cases h),
            (fun h => by rw [hst] at h; cases h), (fun _ _ _ => ⟨rfl, rfl⟩)⟩)⟩
      · rename_i hst
        obtain ⟨tm, htw, htm1, htm2, htm3, htm4, htm5, htm6⟩ := enter_time_wait_spec iR iM eR eM c c.now
        refine ⟨.Go, _, ?_,
          (fun h => absurd hgtv (by simpa [hfin] using h)),
          (fun _ => ⟨(fun h => by rw [hst] at h; cases h),
            (fun _ => ⟨rfl, tm, rfl, htm1, htm2, htm3, htm4, htm5, htm6⟩),
            (fun h => by rw [hst] at h; cases h), (fun _ h _ => absurd hst h)⟩)⟩
        rw [htw, bind_ok]
      · rename_i hst
        refine ⟨.Drop, _, ?_,
          (fun h => absurd hgtv (by simpa [hfin] using h)),
          (fun _ => ⟨(fun h => by rw [hst] at h; cases h), (fun h => by rw [hst] at h; cases h),
            (fun _ => ⟨rfl, rfl⟩), (fun _ _ h => absurd hst h)⟩)⟩
        rw [close_row_spec, bind_ok]
      · rename_i hst
        exact ⟨.Go, c, rfl, (fun h => absurd hgtv (by simpa [hfin] using h)),
          (fun _ => ⟨(fun h => by rw [hst] at h; cases h), (fun h => by rw [hst] at h; cases h),
            (fun h => by rw [hst] at h; cases h), (fun _ _ _ => ⟨rfl, rfl⟩)⟩)⟩
    · have hngtv : ¬ (c.send.una.val > at'.val) := hgt
      refine ⟨.Go, c, ?_, fun _ => ⟨rfl, rfl⟩,
        fun h => absurd (by simpa [hfin] using h) hngtv⟩
      simp only [hgt, decide_false, Bool.false_eq_true, ↓reduceIte]

/-! ## `refresh_cold_mask_spec` and `arrive_fin_spec` -/

theorem refresh_cold_mask_spec (c : conn.Conn B E) :
    ∃ cm : U8, conn.Conn.refresh_cold_mask iR iM eR eM c = ok { c with cold_mask := cm } ∧
      (cm.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      ColdMaskSound { c with cold_mask := cm } := by
  obtain ⟨mask, run, deferred⟩ :=
    TcpLayerTopTimersTickRow.refresh_cold_mask_spec iR iM eR eM c
  exact ⟨mask, run, deferred,
    (TcpLayerTopTimersTickCalmMask.refresh_cold_mask_sound iR iM eR eM c _ run).2⟩

theorem refresh_cold_mask_echo {c row : conn.Conn B E}
    (run : conn.Conn.refresh_cold_mask iR iM eR eM c = ok row)
    (echo : EchoRow c) : EchoRow row := by
  obtain ⟨_, selected, _⟩ := refresh_cold_mask_spec iR iM eR eM c
  have same := Result.ok_injective (run.symm.trans selected)
  rw [same]
  exact echo

/-- Reset either restores the saved echo or clears the saved incarnation
while preserving the live echo. -/
theorem reset_echo {c row : conn.Conn B E}
    (run : arrive.Conn.reset iR iM eR eM c = ok row)
    (echo : EchoRow c) : EchoRow row := by
  unfold arrive.Conn.reset at run
  obtain ⟨⟨_, _⟩, _, run⟩ := TcpLayerScoreboard.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  split at run
  · exact restore_time_wait_echo_negotiated iR iM eR eM run echo.2
  · obtain ⟨_, _, run⟩ := TcpLayerScoreboard.bind_ok_inv run
    obtain ⟨⟨_, _⟩, _, run⟩ := TcpLayerScoreboard.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain ⟨afterReset, reset, run⟩ := TcpLayerScoreboard.bind_ok_inv run
    have after : EchoRow afterReset := by
      split at reset
      · exact listen_again_echo iR iM eR eM reset echo.1
      · obtain ⟨_, closed, reset⟩ := TcpLayerScoreboard.bind_ok_inv reset
        obtain ⟨_, _, reset⟩ := TcpLayerScoreboard.bind_ok_inv reset
        obtain ⟨_, _, reset⟩ := TcpLayerScoreboard.bind_ok_inv reset
        obtain ⟨_, _, reset⟩ := TcpLayerScoreboard.bind_ok_inv reset
        obtain ⟨_, _, reset⟩ := TcpLayerScoreboard.bind_ok_inv reset
        have next := close_row_echo iR iM eR eM closed echo.1
        rw [← Result.ok_injective reset]
        exact next
    obtain ⟨_, refreshed, run⟩ := TcpLayerScoreboard.bind_ok_inv run
    have next := refresh_cold_mask_echo iR iM eR eM refreshed after
    rw [← Result.ok_injective run]
    exact next

theorem after_ack_echo {c row : conn.Conn B E} {step : arrive.Step}
    (run : arrive.Conn.after_ack iR iM eR eM c = ok (step, row))
    (echo : EchoRow c) : EchoRow row := by
  unfold arrive.Conn.after_ack at run
  obtain ⟨⟨_, _⟩, _, run⟩ := TcpLayerScoreboard.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  split at run
  · cases state : c.state <;> rw [state] at run
    all_goals try
      rw [← (Prod.mk.inj (Result.ok_injective run)).2]
      exact echo
    case FinWait1 =>
      obtain ⟨_, _, run⟩ := TcpLayerScoreboard.bind_ok_inv run
      split at run
      · obtain ⟨_, armed, run⟩ := TcpLayerScoreboard.bind_ok_inv run
        have next := arm_idle_echo iR iM eR eM armed echo
        rw [← (Prod.mk.inj (Result.ok_injective run)).2]
        exact next
      · rw [← (Prod.mk.inj (Result.ok_injective run)).2]
        exact echo
    case Closing =>
      obtain ⟨_, entered, run⟩ := TcpLayerScoreboard.bind_ok_inv run
      rw [← (Prod.mk.inj (Result.ok_injective run)).2]
      exact enter_time_wait_echo_negotiated iR iM eR eM entered echo
    case LastAck =>
      obtain ⟨_, closed, run⟩ := TcpLayerScoreboard.bind_ok_inv run
      rw [← (Prod.mk.inj (Result.ok_injective run)).2]
      exact close_row_echo iR iM eR eM closed echo.1
  · rw [← (Prod.mk.inj (Result.ok_injective run)).2]
    exact echo

theorem after_fin_sent_echo {c row : conn.Conn B E}
    (run : output.Conn.after_fin_sent iR iM eR eM c = ok row)
    (echo : EchoRow c) : EchoRow row := by
  unfold output.Conn.after_fin_sent at run
  cases state : c.state <;> simp only [state] at run
  all_goals try
    rw [← Result.ok_injective run]
    exact echo
  case SynReceived =>
    split at run
    · obtain ⟨_, saved, run⟩ := TcpLayerScoreboard.bind_ok_inv run
      rw [← Result.ok_injective run]
      exact ⟨echo.1, saved_none_echo saved⟩
    · rw [← Result.ok_injective run]
      exact echo

theorem user_close_echo {c row : conn.Conn B E} {reply : core.result.Result Unit user.CallError}
    (run : user.Conn.close iR iM eR eM c = ok (reply, row))
    (echo : EchoRow c) : EchoRow row := by
  obtain ⟨_, _, actual, fin, closed, closing, listening, synSent, waiting, established⟩ :=
    TcpLayerTopCloseSpec.close_spec iR iM eR eM c
  rw [(Prod.mk.inj (Result.ok_injective (run.symm.trans actual))).2]
  by_cases empty : c.send.fin = .None
  · cases state : c.state
    case Closed =>
      rw [(closed empty state).2]
      exact echo
    case Listen =>
      rw [(listening empty state).2]
      exact ⟨echo.1, reopen_none_echo reopenState_NONE_eq⟩
    case SynSent =>
      rw [(synSent empty state).2]
      exact ⟨echo.1, reopen_none_echo reopenState_NONE_eq⟩
    case SynReceived =>
      rw [(waiting empty (Or.inl state)).2]
      exact echo
    case CloseWait =>
      rw [(waiting empty (Or.inr state)).2]
      exact echo
    case Established =>
      obtain ⟨_, unarmed, armed⟩ := established empty state
      cases idle : c.idle
      · rw [unarmed idle]
        exact echo
      · obtain ⟨_, _, armed⟩ := armed idle
        rw [armed]
        exact echo
    all_goals
      rw [(closing empty (by simp [ClosingState, state])).2]
      exact echo
  · rw [(fin empty).2]
    exact echo

theorem user_abort_echo {c row : conn.Conn B E} {reply : core.result.Result Unit user.CallError}
    (run : user.Conn.abort iR iM eR eM c = ok (reply, row))
    (echo : EchoRow c) : EchoRow row := by
  obtain ⟨_, _, actual, gone, abort⟩ := TcpLayerTopCloseSpec.abort_spec iR iM eR eM c
  rw [(Prod.mk.inj (Result.ok_injective (run.symm.trans actual))).2]
  by_cases closed : c.state = .Closed
  · rw [(gone closed).2]
    exact echo
  · rw [(abort closed).2.1]
    exact ⟨echo.1, reopen_none_echo reopenState_NONE_eq⟩

/-- The ECN setting controls offers. It keeps both the negotiated setting
and the echo obligation, even when it refreshes the cold mask. -/
theorem set_ecn_echo {c row : conn.Conn B E} {enabled : Bool}
    (run : conn.Conn.set_ecn iR iM eR eM c enabled = ok row)
    (echo : EchoRow c) : EchoRow row := by
  unfold conn.Conn.set_ecn at run
  cases state : c.state <;>
    simp only [state, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at run
  all_goals try
    have same := Result.ok_injective run
    rw [← same]
    exact echo
  case Closed =>
    cases enabled <;> simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at run <;>
      exact refresh_cold_mask_echo iR iM eR eM run echo
  case Listen =>
    cases enabled <;> simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at run <;>
      exact refresh_cold_mask_echo iR iM eR eM run echo
  case SynSent =>
    split at run
    · cases enabled <;> simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at run <;>
        exact refresh_cold_mask_echo iR iM eR eM run echo
    · have same := Result.ok_injective run
      rw [← same]
      exact echo

/-- The shared SYN option handler preserves the ECN agreement and the echo
while setting the other options. -/
theorem agree_echo {c row : conn.Conn B E} {mss : Option U16} {scale : Option U8}
    {stamps : Option (U32 × U32)} {sack : fictionet_proto_tcp.segment.Permitted}
    {shift : U8}
    (run : arrive.Conn.agree iR iM eR eM c mss scale stamps sack shift = ok row)
    (echo : EchoRow c) : EchoRow row := by
  unfold arrive.Conn.agree at run
  obtain ⟨⟨_, _⟩, _, run⟩ := TcpLayerScoreboard.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  obtain ⟨⟨_, _⟩, _, run⟩ := TcpLayerScoreboard.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  obtain ⟨_, _, run⟩ := TcpLayerScoreboard.bind_ok_inv run
  obtain ⟨⟨_, _, _⟩, _, run⟩ := TcpLayerScoreboard.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  obtain ⟨⟨_, _, _, _, _⟩, _, run⟩ := TcpLayerScoreboard.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  obtain ⟨_, _, run⟩ := TcpLayerScoreboard.bind_ok_inv run
  obtain ⟨_, _, run⟩ := TcpLayerScoreboard.bind_ok_inv run
  obtain ⟨_, _, run⟩ := TcpLayerScoreboard.bind_ok_inv run
  obtain ⟨_, _, run⟩ := TcpLayerScoreboard.bind_ok_inv run
  obtain ⟨_, _, run⟩ := TcpLayerScoreboard.bind_ok_inv run
  obtain ⟨_, _, run⟩ := TcpLayerScoreboard.bind_ok_inv run
  obtain ⟨_, _, run⟩ := TcpLayerScoreboard.bind_ok_inv run
  obtain ⟨_, _, run⟩ := TcpLayerScoreboard.bind_ok_inv run
  exact refresh_cold_mask_echo iR iM eR eM run echo

theorem arrive_fin_echo {c row : conn.Conn B E}
    (run : arrive.Conn.arrive_fin iR iM eR eM c = ok row)
    (echo : EchoRow c) : EchoRow row := by
  unfold arrive.Conn.arrive_fin at run
  split at run
  · obtain ⟨⟨_, _⟩, _, run⟩ := TcpLayerScoreboard.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    split at run
    · obtain ⟨_, entered, run⟩ := TcpLayerScoreboard.bind_ok_inv run
      have next := enter_time_wait_echo_negotiated iR iM eR eM entered echo
      rw [← Result.ok_injective run]
      exact next
    · rw [← Result.ok_injective run]
      exact echo
  · obtain ⟨_, _, run⟩ := TcpLayerScoreboard.bind_ok_inv run
    obtain ⟨_, _, run⟩ := TcpLayerScoreboard.bind_ok_inv run
    obtain ⟨marked, refreshed, run⟩ := TcpLayerScoreboard.bind_ok_inv run
    have after := refresh_cold_mask_echo iR iM eR eM refreshed echo
    cases state : marked.state <;> rw [state] at run
    all_goals try
      rw [← Result.ok_injective run]
      exact after
    case SynReceived | Established =>
      obtain ⟨_, _, run⟩ := TcpLayerScoreboard.bind_ok_inv run
      split at run
      · exact arm_idle_echo iR iM eR eM run after
      · rw [← Result.ok_injective run]
        exact after
    case FinWait1 =>
      obtain ⟨⟨_, _⟩, _, run⟩ := TcpLayerScoreboard.bind_ok_inv run
      simp only [uncurry_apply_pair] at run
      split at run
      · exact enter_time_wait_echo_negotiated iR iM eR eM run after
      · obtain ⟨_, _, run⟩ := TcpLayerScoreboard.bind_ok_inv run
        split at run
        · exact arm_idle_echo iR iM eR eM run after
        · rw [← Result.ok_injective run]
          exact after
    case FinWait2 => exact enter_time_wait_echo_negotiated iR iM eR eM run after

theorem arrive_fin_spec (c : conn.Conn B E) (hrx_lim : c.recv.next.val < seq.LIMIT.val) :
    ∃ c', arrive.Conn.arrive_fin iR iM eR eM c = ok c' ∧
      (c.recv.fin = true →
        (c.state = .TimeWait →
          ∃ tm : conn.Timers,
            c' = { c with
              state := .TimeWait, changed := true, ack_owed := true, timers := tm,
              keep_alive_at := seq.FAR, user_timeout_at := seq.FAR,
              reopen := { c.reopen with tw_at_far := decide (c.now.val + 2 * TcpProtoSpec.mslMs = seq.FAR.val) } } ∧
            tm.retransmit = seq.FAR ∧ tm.ack = seq.FAR ∧ tm.persist = seq.FAR ∧ tm.idle = seq.FAR ∧
            tm.time_wait.val = min (c.now.val + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
            tm.wake = tm.time_wait) ∧
        (c.state ≠ .TimeWait → c' = { c with ack_owed := true })) ∧
      (c.recv.fin = false →
        ∃ next1 : U64, next1.val = c.recv.next.val + 1 ∧
        ∃ cm : U8,
          (cm.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
          let c1 : conn.Conn B E :=
            { c with
              cold_mask := cm,
              recv := { c.recv with next := next1, fin := true, early := { c.recv.early with len := 0#usize } } }
          ColdMaskSound c1 ∧
          (c.state = .Established →
            (c.idle = .Off → c' = { c1 with state := .CloseWait, ack_owed := true, changed := true }) ∧
            (c.idle = .On → ∃ idl w : U64,
              let c2 := { c1 with state := .CloseWait, ack_owed := true, changed := true }
              c' = { c2 with
                timers := { c1.timers with idle := idl, wake := w },
                keep_alive_at := keepAliveVal c2, user_timeout_at := userTimeoutVal c2 } ∧
              idl.val = min (keepAliveVal c2).val (userTimeoutVal c2).val ∧
              w.val = min c1.timers.retransmit.val
                (min c1.timers.ack.val (min c1.timers.time_wait.val (min c1.timers.persist.val idl.val))))) ∧
          (c.state = .FinWait1 →
            ((c.send.fin = .None ∨ c.send.fin = .Queued) →
              (c.idle = .Off → c' = { c1 with state := .Closing, ack_owed := true, changed := true }) ∧
              (c.idle = .On → ∃ idl w : U64,
                let c2 := { c1 with state := .Closing, ack_owed := true, changed := true }
                c' = { c2 with
                  timers := { c1.timers with idle := idl, wake := w },
                  keep_alive_at := keepAliveVal c2, user_timeout_at := userTimeoutVal c2 } ∧
                idl.val = min (keepAliveVal c2).val (userTimeoutVal c2).val ∧
                w.val = min c1.timers.retransmit.val
                  (min c1.timers.ack.val (min c1.timers.time_wait.val (min c1.timers.persist.val idl.val))))) ∧
            (∀ at', c.send.fin = .Sent at' →
              (c.send.una.val > at'.val →
                ∃ tm : conn.Timers,
                  c' = { c1 with
                    state := .TimeWait, ack_owed := true, changed := true, timers := tm,
                    keep_alive_at := seq.FAR, user_timeout_at := seq.FAR,
                    reopen := { c1.reopen with tw_at_far := decide (c.now.val + 2 * TcpProtoSpec.mslMs = seq.FAR.val) } } ∧
                  tm.retransmit = seq.FAR ∧ tm.ack = seq.FAR ∧ tm.persist = seq.FAR ∧ tm.idle = seq.FAR ∧
                  tm.time_wait.val = min (c.now.val + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
                  tm.wake = tm.time_wait) ∧
              (¬ (c.send.una.val > at'.val) →
                (c.idle = .Off → c' = { c1 with state := .Closing, ack_owed := true, changed := true }) ∧
                (c.idle = .On → ∃ idl w : U64,
                  let c2 := { c1 with state := .Closing, ack_owed := true, changed := true }
                  c' = { c2 with
                    timers := { c1.timers with idle := idl, wake := w },
                    keep_alive_at := keepAliveVal c2, user_timeout_at := userTimeoutVal c2 } ∧
                  idl.val = min (keepAliveVal c2).val (userTimeoutVal c2).val ∧
                  w.val = min c1.timers.retransmit.val
                    (min c1.timers.ack.val (min c1.timers.time_wait.val (min c1.timers.persist.val idl.val))))))) ∧
          (c.state = .FinWait2 →
            ∃ tm : conn.Timers,
              c' = { c1 with
                state := .TimeWait, ack_owed := true, changed := true, timers := tm,
                keep_alive_at := seq.FAR, user_timeout_at := seq.FAR,
                reopen := { c1.reopen with tw_at_far := decide (c.now.val + 2 * TcpProtoSpec.mslMs = seq.FAR.val) } } ∧
              tm.retransmit = seq.FAR ∧ tm.ack = seq.FAR ∧ tm.persist = seq.FAR ∧ tm.idle = seq.FAR ∧
              tm.time_wait.val = min (c.now.val + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
              tm.wake = tm.time_wait) ∧
          ((c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck ∨ c.state = .TimeWait) →
            c' = { c1 with ack_owed := true, changed := true })) := by
  unfold arrive.Conn.arrive_fin
  have hse_ack : ∀ st, c.state = st →
      ({ c with state := st, ack_owed := true } : conn.Conn B E) = { c with ack_owed := true } :=
    fun _ h => by rw [← h]
  have hse_id : ∀ st, c.state = st → ({ c with state := st } : conn.Conn B E) = c :=
    fun _ h => by rw [← h]
  cases hrf : c.recv.fin with
  | true =>
    simp only [hrf, ↓reduceIte]
    split
    all_goals (
      rename_i hst
      simp only [bind_ok, uncurry_apply_pair, ↓reduceIte, Bool.false_eq_true])
    · refine ⟨{ c with ack_owed := true }, congrArg ok (hse_ack _ hst),
        (fun _ => ⟨(fun h => by rw [hst] at h; cases h), (fun _ => rfl)⟩), (fun h => by cases h)⟩
    · refine ⟨{ c with ack_owed := true }, congrArg ok (hse_ack _ hst),
        (fun _ => ⟨(fun h => by rw [hst] at h; cases h), (fun _ => rfl)⟩), (fun h => by cases h)⟩
    · refine ⟨{ c with ack_owed := true }, congrArg ok (hse_ack _ hst),
        (fun _ => ⟨(fun h => by rw [hst] at h; cases h), (fun _ => rfl)⟩), (fun h => by cases h)⟩
    · refine ⟨{ c with ack_owed := true }, congrArg ok (hse_ack _ hst),
        (fun _ => ⟨(fun h => by rw [hst] at h; cases h), (fun _ => rfl)⟩), (fun h => by cases h)⟩
    · refine ⟨{ c with ack_owed := true }, congrArg ok (hse_ack _ hst),
        (fun _ => ⟨(fun h => by rw [hst] at h; cases h), (fun _ => rfl)⟩), (fun h => by cases h)⟩
    · refine ⟨{ c with ack_owed := true }, congrArg ok (hse_ack _ hst),
        (fun _ => ⟨(fun h => by rw [hst] at h; cases h), (fun _ => rfl)⟩), (fun h => by cases h)⟩
    · refine ⟨{ c with ack_owed := true }, congrArg ok (hse_ack _ hst),
        (fun _ => ⟨(fun h => by rw [hst] at h; cases h), (fun _ => rfl)⟩), (fun h => by cases h)⟩
    · refine ⟨{ c with ack_owed := true }, congrArg ok (hse_ack _ hst),
        (fun _ => ⟨(fun h => by rw [hst] at h; cases h), (fun _ => rfl)⟩), (fun h => by cases h)⟩
    · refine ⟨{ c with ack_owed := true }, congrArg ok (hse_ack _ hst),
        (fun _ => ⟨(fun h => by rw [hst] at h; cases h), (fun _ => rfl)⟩), (fun h => by cases h)⟩
    · refine ⟨{ c with ack_owed := true }, congrArg ok (hse_ack _ hst),
        (fun _ => ⟨(fun h => by rw [hst] at h; cases h), (fun _ => rfl)⟩), (fun h => by cases h)⟩
    · obtain ⟨tm, htw, h1, h2, h3, h4, h5, h6⟩ := enter_time_wait_spec iR iM eR eM c c.now
      refine ⟨_, ?_,
        (fun _ => ⟨(fun _ => ⟨tm, rfl, h1, h2, h3, h4, h5, h6⟩), (fun h => absurd hst h)⟩),
        (fun h => by cases h)⟩
      rw [hse_id _ hst, htw, bind_ok]
  | false =>
    have hlim : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
    have hmax : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
      rw [UScalar.max_def]; simp [UScalarTy.numBits]
    have h1v : (1#u64).val = 1 := rfl
    obtain ⟨next1, hadd, haddv⟩ := ok_of_spec
      (UScalar.add_spec (x := c.recv.next) (y := 1#u64) (by rw [hmax, h1v]; omega))
    let c0 : conn.Conn B E :=
      { c with recv := { c.recv with next := next1, fin := true, early := { c.recv.early with len := 0#usize } } }
    obtain ⟨cm, hrcm, hdef, hcms⟩ := refresh_cold_mask_spec iR iM eR eM c0
    let c1 : conn.Conn B E :=
      { c with
        cold_mask := cm,
        recv := { c.recv with next := next1, fin := true, early := { c.recv.early with len := 0#usize } } }
    have hc1_eq : ({ c0 with cold_mask := cm } : conn.Conn B E) = c1 := rfl
    have hc1_st : c1.state = c.state := rfl
    have hc1_fin : c1.send.fin = c.send.fin := rfl
    have hc1_una : c1.send.una = c.send.una := rfl
    have hc1_idle : c1.idle = c.idle := rfl
    have hc1_now : c1.now = c.now := rfl
    simp only [hrf, Bool.false_eq_true, ↓reduceIte]
    rw [hadd, bind_ok, assemble.Runs.clear, bind_ok, hrcm, bind_ok, hc1_eq]
    split
    · rename_i hst; rw [hc1_st] at hst
      refine ⟨{ c1 with ack_owed := true, changed := true }, rfl, (fun h => by cases h),
        (fun _ => ⟨next1, haddv, cm, hdef, hcms, (fun h => by rw [hst] at h; cases h),
          (fun h => by rw [hst] at h; cases h), (fun h => by rw [hst] at h; cases h),
          (fun _ => rfl)⟩)⟩
    · rename_i hst; rw [hc1_st] at hst
      refine ⟨{ c1 with ack_owed := true, changed := true }, rfl, (fun h => by cases h),
        (fun _ => ⟨next1, haddv, cm, hdef, hcms, (fun h => by rw [hst] at h; cases h),
          (fun h => by rw [hst] at h; cases h), (fun h => by rw [hst] at h; cases h),
          (fun _ => rfl)⟩)⟩
    · rename_i hst; rw [hc1_st] at hst
      refine ⟨{ c1 with ack_owed := true, changed := true }, rfl, (fun h => by cases h),
        (fun _ => ⟨next1, haddv, cm, hdef, hcms, (fun h => by rw [hst] at h; cases h),
          (fun h => by rw [hst] at h; cases h), (fun h => by rw [hst] at h; cases h),
          (fun _ => rfl)⟩)⟩
    · rename_i hst; rw [hc1_st] at hst
      rcases (by cases c.idle <;> simp : c.idle = .Off ∨ c.idle = .On) with hid | hid
      · refine ⟨{ c1 with state := .CloseWait, ack_owed := true, changed := true }, ?_, (fun h => by cases h),
          (fun _ => ⟨next1, haddv, cm, hdef, hcms, (fun h => by rw [hst] at h; cases h),
            (fun h => by rw [hst] at h; cases h), (fun h => by rw [hst] at h; cases h),
            (fun h => by rcases h with h | h | h | h <;> rw [hst] at h <;> cases h)⟩)⟩
        rw [idle_on_spec]; simp only [hc1_idle, hid, bind_ok, Bool.false_eq_true, ↓reduceIte]
      · let c2 := { c1 with state := .CloseWait, ack_owed := true, changed := true }
        obtain ⟨idl, w, harm, -, -⟩ := arm_idle_general_spec iR iM eR eM c2
        refine ⟨{ c2 with
            timers := { c2.timers with idle := idl, wake := w },
            keep_alive_at := keepAliveVal c2,
            user_timeout_at := userTimeoutVal c2 }, ?_, (fun h => by cases h),
          (fun _ => ⟨next1, haddv, cm, hdef, hcms, (fun h => by rw [hst] at h; cases h),
            (fun h => by rw [hst] at h; cases h), (fun h => by rw [hst] at h; cases h),
            (fun h => by rcases h with h | h | h | h <;> rw [hst] at h <;> cases h)⟩)⟩
        rw [idle_on_spec]
        have hm_on : (match c1.idle with | conn.Idle.Off => false | conn.Idle.On => true) = true := by
          rw [hc1_idle, hid]
        rw [hm_on, bind_ok]; simp only [↓reduceIte]
        exact harm
    · rename_i hst; rw [hc1_st] at hst
      rcases (by cases c.idle <;> simp : c.idle = .Off ∨ c.idle = .On) with hid | hid
      · refine ⟨{ c1 with state := .CloseWait, ack_owed := true, changed := true }, ?_, (fun h => by cases h),
          (fun _ => ⟨next1, haddv, cm, hdef, hcms,
            (fun _ => ⟨(fun _ => rfl), (fun h => by rw [hid] at h; cases h)⟩),
            (fun h => by rw [hst] at h; cases h), (fun h => by rw [hst] at h; cases h),
            (fun h => by rcases h with h | h | h | h <;> rw [hst] at h <;> cases h)⟩)⟩
        rw [idle_on_spec]; simp only [hc1_idle, hid, bind_ok, Bool.false_eq_true, ↓reduceIte]
      · let c2 := { c1 with state := .CloseWait, ack_owed := true, changed := true }
        obtain ⟨idl, w, harm, hidlv, hwv⟩ := arm_idle_general_spec iR iM eR eM c2
        refine ⟨_, ?_, (fun h => by cases h),
          (fun _ => ⟨next1, haddv, cm, hdef, hcms,
            (fun _ => ⟨(fun h => by rw [hid] at h; cases h), (fun _ => ⟨idl, w, rfl, hidlv, hwv⟩)⟩),
            (fun h => by rw [hst] at h; cases h), (fun h => by rw [hst] at h; cases h),
            (fun h => by rcases h with h | h | h | h <;> rw [hst] at h <;> cases h)⟩)⟩
        rw [idle_on_spec]
        have hm_on : (match c1.idle with | conn.Idle.Off => false | conn.Idle.On => true) = true := by
          rw [hc1_idle, hid]
        rw [hm_on, bind_ok]; simp only [↓reduceIte]
        exact harm
    · rename_i hst; rw [hc1_st] at hst
      split
      · rename_i hfin; rw [hc1_fin] at hfin
        have hf_eta : ({ c1 with
            state := .Closing, ack_owed := true, changed := true,
            send := { c1.send with fin := conn.Fin.None } } : conn.Conn B E) =
            { c1 with state := .Closing, ack_owed := true, changed := true } := by
          have : c1.send.fin = conn.Fin.None := by rw [hc1_fin, hfin]
          rw [← this]
        rcases (by cases c.idle <;> simp : c.idle = .Off ∨ c.idle = .On) with hid | hid
        · refine ⟨{ c1 with state := .Closing, ack_owed := true, changed := true }, ?_, (fun h => by cases h),
            (fun _ => ⟨next1, haddv, cm, hdef, hcms, (fun h => by rw [hst] at h; cases h),
              (fun _ => ⟨(fun _ => ⟨(fun _ => rfl), (fun h => by rw [hid] at h; cases h)⟩), (fun _ h => by rw [hfin] at h; cases h)⟩),
              (fun h => by rw [hst] at h; cases h), (fun h => by rcases h with h | h | h | h <;> rw [hst] at h <;> cases h)⟩)⟩
          simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, hf_eta]
          rw [idle_on_spec]; simp only [hc1_idle, hid, bind_ok, Bool.false_eq_true, ↓reduceIte]
        · let c2 := { c1 with state := .Closing, ack_owed := true, changed := true }
          obtain ⟨idl, w, harm, hidlv, hwv⟩ := arm_idle_general_spec iR iM eR eM c2
          refine ⟨_, ?_, (fun h => by cases h),
            (fun _ => ⟨next1, haddv, cm, hdef, hcms, (fun h => by rw [hst] at h; cases h),
              (fun _ => ⟨(fun _ => ⟨(fun h => by rw [hid] at h; cases h), (fun _ => ⟨idl, w, rfl, hidlv, hwv⟩)⟩), (fun _ h => by rw [hfin] at h; cases h)⟩),
              (fun h => by rw [hst] at h; cases h), (fun h => by rcases h with h | h | h | h <;> rw [hst] at h <;> cases h)⟩)⟩
          simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, hf_eta]
          rw [idle_on_spec]
          have hm_on : (match c1.idle with | conn.Idle.Off => false | conn.Idle.On => true) = true := by
            rw [hc1_idle, hid]
          rw [hm_on, bind_ok]; simp only [↓reduceIte]
          exact harm
      · rename_i hfin; rw [hc1_fin] at hfin
        have hf_eta : ({ c1 with
            state := .Closing, ack_owed := true, changed := true,
            send := { c1.send with fin := conn.Fin.Queued } } : conn.Conn B E) =
            { c1 with state := .Closing, ack_owed := true, changed := true } := by
          have : c1.send.fin = conn.Fin.Queued := by rw [hc1_fin, hfin]
          rw [← this]
        rcases (by cases c.idle <;> simp : c.idle = .Off ∨ c.idle = .On) with hid | hid
        · refine ⟨{ c1 with state := .Closing, ack_owed := true, changed := true }, ?_, (fun h => by cases h),
            (fun _ => ⟨next1, haddv, cm, hdef, hcms, (fun h => by rw [hst] at h; cases h),
              (fun _ => ⟨(fun _ => ⟨(fun _ => rfl), (fun h => by rw [hid] at h; cases h)⟩), (fun _ h => by rw [hfin] at h; cases h)⟩),
              (fun h => by rw [hst] at h; cases h), (fun h => by rcases h with h | h | h | h <;> rw [hst] at h <;> cases h)⟩)⟩
          simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, hf_eta]
          rw [idle_on_spec]; simp only [hc1_idle, hid, bind_ok, Bool.false_eq_true, ↓reduceIte]
        · let c2 := { c1 with state := .Closing, ack_owed := true, changed := true }
          obtain ⟨idl, w, harm, hidlv, hwv⟩ := arm_idle_general_spec iR iM eR eM c2
          refine ⟨_, ?_, (fun h => by cases h),
            (fun _ => ⟨next1, haddv, cm, hdef, hcms, (fun h => by rw [hst] at h; cases h),
              (fun _ => ⟨(fun _ => ⟨(fun h => by rw [hid] at h; cases h), (fun _ => ⟨idl, w, rfl, hidlv, hwv⟩)⟩), (fun _ h => by rw [hfin] at h; cases h)⟩),
              (fun h => by rw [hst] at h; cases h), (fun h => by rcases h with h | h | h | h <;> rw [hst] at h <;> cases h)⟩)⟩
          simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, hf_eta]
          rw [idle_on_spec]
          have hm_on : (match c1.idle with | conn.Idle.Off => false | conn.Idle.On => true) = true := by
            rw [hc1_idle, hid]
          rw [hm_on, bind_ok]; simp only [↓reduceIte]
          exact harm
      · rename_i at' hfin; rw [hc1_fin] at hfin
        have hf_eta_tw : ({ c1 with
            ack_owed := true, changed := true,
            send := { c1.send with fin := conn.Fin.Sent at' } } : conn.Conn B E) =
            { c1 with ack_owed := true, changed := true } := by
          have : c1.send.fin = conn.Fin.Sent at' := by rw [hc1_fin, hfin]
          rw [← this]
        have hf_eta_cl : ({ c1 with
            state := .Closing, ack_owed := true, changed := true,
            send := { c1.send with fin := conn.Fin.Sent at' } } : conn.Conn B E) =
            { c1 with state := .Closing, ack_owed := true, changed := true } := by
          have : c1.send.fin = conn.Fin.Sent at' := by rw [hc1_fin, hfin]
          rw [← this]
        by_cases hgt : c.send.una > at'
        · have hgtv : c.send.una.val > at'.val := hgt
          obtain ⟨tm, htw, h1, h2, h3, h4, h5, h6⟩ :=
            enter_time_wait_spec iR iM eR eM { c1 with ack_owed := true, changed := true } c.now
          refine ⟨_, ?_, (fun h => by cases h),
            (fun _ => ⟨next1, haddv, cm, hdef, hcms, (fun h => by rw [hst] at h; cases h),
              (fun _ => ⟨(fun h => by rw [hfin] at h; rcases h with h | h <;> cases h),
                (fun at0 hat0 => by
                  rw [hfin] at hat0; cases hat0
                  exact ⟨(fun _ => ⟨tm, rfl, h1, h2, h3, h4, h5, h6⟩), (fun h => absurd hgtv h)⟩)⟩),
              (fun h => by rw [hst] at h; cases h), (fun h => by rcases h with h | h | h | h <;> rw [hst] at h <;> cases h)⟩)⟩
          simp only [hc1_una, hgt, decide_true, ↓reduceIte, bind_ok, uncurry_apply_pair, hc1_now, hf_eta_tw]
          exact htw
        · have hngtv : ¬ (c.send.una.val > at'.val) := hgt
          rcases (by cases c.idle <;> simp : c.idle = .Off ∨ c.idle = .On) with hid | hid
          · refine ⟨{ c1 with state := .Closing, ack_owed := true, changed := true }, ?_, (fun h => by cases h),
              (fun _ => ⟨next1, haddv, cm, hdef, hcms, (fun h => by rw [hst] at h; cases h),
                (fun _ => ⟨(fun h => by rw [hfin] at h; rcases h with h | h <;> cases h),
                  (fun at0 hat0 => by
                    rw [hfin] at hat0; cases hat0
                    exact ⟨(fun h => absurd h hngtv), (fun _ => ⟨(fun _ => rfl), (fun h => by rw [hid] at h; cases h)⟩)⟩)⟩),
                (fun h => by rw [hst] at h; cases h), (fun h => by rcases h with h | h | h | h <;> rw [hst] at h <;> cases h)⟩)⟩
            simp only [hc1_una, hgt, decide_false, Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair, hf_eta_cl]
            rw [idle_on_spec]; simp only [hc1_idle, hid, bind_ok, Bool.false_eq_true, ↓reduceIte]; rfl
          · let c2 := { c1 with state := .Closing, ack_owed := true, changed := true }
            obtain ⟨idl, w, harm, hidlv, hwv⟩ := arm_idle_general_spec iR iM eR eM c2
            refine ⟨_, ?_, (fun h => by cases h),
              (fun _ => ⟨next1, haddv, cm, hdef, hcms, (fun h => by rw [hst] at h; cases h),
                (fun _ => ⟨(fun h => by rw [hfin] at h; rcases h with h | h <;> cases h),
                  (fun at0 hat0 => by
                    rw [hfin] at hat0; cases hat0
                    exact ⟨(fun h => absurd h hngtv), (fun _ => ⟨(fun h => by rw [hid] at h; cases h), (fun _ => ⟨idl, w, rfl, hidlv, hwv⟩)⟩)⟩)⟩),
                (fun h => by rw [hst] at h; cases h), (fun h => by rcases h with h | h | h | h <;> rw [hst] at h <;> cases h)⟩)⟩
            simp only [hc1_una, hgt, decide_false, Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair, hf_eta_cl]
            rw [idle_on_spec]
            have hm_on : (match c1.idle with | conn.Idle.Off => false | conn.Idle.On => true) = true := by
              rw [hc1_idle, hid]
            rw [hm_on, bind_ok]; simp only [↓reduceIte]
            exact harm
    · rename_i hst; rw [hc1_st] at hst
      obtain ⟨tm, htw, h1, h2, h3, h4, h5, h6⟩ :=
        enter_time_wait_spec iR iM eR eM { c1 with ack_owed := true, changed := true } c.now
      refine ⟨_, ?_, (fun h => by cases h),
        (fun _ => ⟨next1, haddv, cm, hdef, hcms, (fun h => by rw [hst] at h; cases h),
          (fun h => by rw [hst] at h; cases h), (fun _ => ⟨tm, rfl, h1, h2, h3, h4, h5, h6⟩),
          (fun h => by rw [hst] at h; rcases h with h | h | h | h <;> cases h)⟩)⟩
      rw [hc1_now]; exact htw
    · rename_i hst; rw [hc1_st] at hst
      refine ⟨{ c1 with ack_owed := true, changed := true }, rfl, (fun h => by cases h),
        (fun _ => ⟨next1, haddv, cm, hdef, hcms, (fun h => by rw [hst] at h; cases h),
          (fun h => by rw [hst] at h; cases h), (fun h => by rw [hst] at h; cases h),
          (fun _ => rfl)⟩)⟩
    · rename_i hst; rw [hc1_st] at hst
      refine ⟨{ c1 with ack_owed := true, changed := true }, rfl, (fun h => by cases h),
        (fun _ => ⟨next1, haddv, cm, hdef, hcms, (fun h => by rw [hst] at h; cases h),
          (fun h => by rw [hst] at h; cases h), (fun h => by rw [hst] at h; cases h),
          (fun _ => rfl)⟩)⟩
    · rename_i hst; rw [hc1_st] at hst
      refine ⟨{ c1 with ack_owed := true, changed := true }, rfl, (fun h => by cases h),
        (fun _ => ⟨next1, haddv, cm, hdef, hcms, (fun h => by rw [hst] at h; cases h),
          (fun h => by rw [hst] at h; cases h), (fun h => by rw [hst] at h; cases h),
          (fun _ => rfl)⟩)⟩
    · rename_i hst; rw [hc1_st] at hst
      refine ⟨{ c1 with ack_owed := true, changed := true }, rfl, (fun h => by cases h),
        (fun _ => ⟨next1, haddv, cm, hdef, hcms, (fun h => by rw [hst] at h; cases h),
          (fun h => by rw [hst] at h; cases h), (fun h => by rw [hst] at h; cases h),
          (fun _ => rfl)⟩)⟩

theorem reset_settings_spec (c : conn.Conn B E) :
    let c0 : conn.Conn B E :=
      { c with
        nagle := conn.Nagle.On,
        idle := conn.Idle.Off,
        ack_delay_ms := 0#u64,
        keep_alive_ms := seq.FAR,
        user_timeout_ms := seq.FAR,
        keep_alive_at := seq.FAR,
        user_timeout_at := seq.FAR,
        keep_alive_owed := conn.KeepAlive.No,
        retrans := conn.RetransLimits.DEFAULT,
        tos := 0#u8,
        hop_limit := none,
        reports := { c.reports with enabled := conn.ReportSwitch.On },
        challenge := conn.ChallengeLimit.DEFAULT,
        ecn := conn.EcnState.OFF,
        cc := conn.Cc.DEFAULT,
        offer_timestamps := false }
    ∃ cm : U8, user.Conn.reset_settings iR iM eR eM c = ok { c0 with cold_mask := cm } ∧
      (cm.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      ColdMaskSound { c0 with cold_mask := cm } := by
  intro c0
  unfold user.Conn.reset_settings
  exact refresh_cold_mask_spec iR iM eR eM c0

theorem reset_settings_echo_row {c row : conn.Conn B E}
    (run : user.Conn.reset_settings iR iM eR eM c = ok row)
    (saved : EchoNegotiated c.reopen.saved.agreed c.reopen.saved.ecn) :
    EchoRow row := by
  obtain ⟨_, selected, _⟩ := reset_settings_spec iR iM eR eM c
  have same := Result.ok_injective (run.symm.trans selected)
  rw [same]
  exact ⟨fun owed => absurd owed (by simp [conn.EcnState.OFF]), saved⟩

theorem open_passive_echo {c row : conn.Conn B E} {port : U16} {bound : conn.Bound}
    {reply : core.result.Result Unit user.CallError}
    (run : user.Conn.open_passive iR iM eR eM c port bound = ok (reply, row))
    (echo : EchoRow c) : EchoRow row := by
  unfold user.Conn.open_passive at run
  obtain ⟨refusal, _, run⟩ := TcpLayerScoreboard.bind_ok_inv run
  cases refusal with
  | some _ =>
    have same := (Prod.mk.inj (Result.ok_injective run)).2
    rw [← same]
    exact echo
  | none =>
    obtain ⟨_, reset, run⟩ := TcpLayerScoreboard.bind_ok_inv run
    obtain ⟨_, _, run⟩ := TcpLayerScoreboard.bind_ok_inv run
    obtain ⟨_, listening, run⟩ := TcpLayerScoreboard.bind_ok_inv run
    have same := (Prod.mk.inj (Result.ok_injective run)).2
    rw [← same]
    exact listen_again_echo iR iM eR eM listening
      (reset_settings_echo_row iR iM eR eM reset echo.2).1

/-! ## `reopen_from_time_wait_spec` -/

private theorem pseudo_const_ok (net : fictionet_proto_tcp.segment.Network) :
    ∃ pc : U64, fictionet_proto_tcp.segment.pseudo_const net = ok pc ∧ pc.val < 2 ^ 36 := by
  have hmax : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
    rw [UScalar.max_def]; simp [UScalarTy.numBits]
  have hcast32 : ∀ x : U32, (UScalar.cast .U64 x).val = x.val ∧ (UScalar.cast .U64 x).val < 2 ^ 32 := fun x => by
    have hb := x.hBounds; change x.val < 2 ^ 32 at hb
    rw [UScalar.cast_val_eq]; simp [UScalarTy.numBits]; omega
  have hproto : (UScalar.cast .U64 fictionet_proto_tcp.segment.PROTOCOL).val = 6 := by
    unfold fictionet_proto_tcp.segment.PROTOCOL
    rw [UScalar.cast_val_eq]; simp [UScalarTy.numBits]
  unfold fictionet_proto_tcp.segment.pseudo_const
  cases net with
  | V4 s d =>
    simp only [lift, bind_ok]
    obtain ⟨_, hs⟩ := hcast32 s; obtain ⟨_, hd⟩ := hcast32 d
    obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (UScalar.add_spec (x := UScalar.cast .U64 s) (y := UScalar.cast .U64 d) (by rw [hmax]; omega))
    obtain ⟨i4, hi4, hi4v⟩ := ok_of_spec (UScalar.add_spec (x := i2) (y := UScalar.cast .U64 fictionet_proto_tcp.segment.PROTOCOL) (by rw [hmax, hi2v, hproto]; omega))
    exact ⟨i4, by rw [hi2, bind_ok, hi4], by omega⟩
  | V6 s d =>
    have hquads : ∀ a : U128, ∃ q : U64, fictionet_proto_tcp.segment.quads a = ok q ∧ q.val < 4 * 2 ^ 32 := fun a => by
      unfold fictionet_proto_tcp.segment.quads
      have hsr : ∀ k : I32, 0 ≤ k.val → k.val < 128 → ∃ r : U128, (a >>> k) = ok r := fun k h0 h1 => by
        obtain ⟨r, hr, -⟩ := ok_of_spec (UScalar.ShiftRight_IScalar_spec a k
          (by omega) (by simp [UScalarTy.numBits]; omega))
        exact ⟨r, hr⟩
      obtain ⟨i0, hi0⟩ := hsr 96#i32 (by decide) (by decide)
      obtain ⟨i3, hi3⟩ := hsr 64#i32 (by decide) (by decide)
      obtain ⟨i7, hi7⟩ := hsr 32#i32 (by decide) (by decide)
      have hc0 := (hcast32 (UScalar.cast .U32 i0)).2
      have hc3 := (hcast32 (UScalar.cast .U32 i3)).2
      have hc7 := (hcast32 (UScalar.cast .U32 i7)).2
      have hca := (hcast32 (UScalar.cast .U32 a)).2
      obtain ⟨i6, hi6, hi6v⟩ := ok_of_spec (UScalar.add_spec (x := UScalar.cast .U64 (UScalar.cast .U32 i0))
        (y := UScalar.cast .U64 (UScalar.cast .U32 i3)) (by rw [hmax]; omega))
      obtain ⟨i10, hi10, hi10v⟩ := ok_of_spec (UScalar.add_spec (x := i6)
        (y := UScalar.cast .U64 (UScalar.cast .U32 i7)) (by rw [hmax, hi6v]; omega))
      obtain ⟨i12, hi12, hi12v⟩ := ok_of_spec (UScalar.add_spec (x := i10)
        (y := UScalar.cast .U64 (UScalar.cast .U32 a)) (by rw [hmax, hi10v]; omega))
      exact ⟨i12, by simp only [hi0, hi3, hi7, hi6, hi10, hi12, bind_ok, lift], by omega⟩
    obtain ⟨qs, hqs, hqsv⟩ := hquads s
    obtain ⟨qd, hqd, hqdv⟩ := hquads d
    obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (UScalar.add_spec (x := qs) (y := qd) (by rw [hmax]; omega))
    obtain ⟨i4, hi4, hi4v⟩ := ok_of_spec (UScalar.add_spec (x := i2)
      (y := UScalar.cast .U64 fictionet_proto_tcp.segment.PROTOCOL) (by rw [hmax, hi2v, hproto]; omega))
    exact ⟨i4, by simp only [hqs, hqd, hi2, hi4, bind_ok, lift], by omega⟩

private theorem shift_for_loop_ok (capacity : Usize) (shift : U8)
    (fuel : Nat) (hfuel : 14 - shift.val ≤ fuel) (hsh : shift.val ≤ 14) :
    ∃ s : U8, output.shift_for_loop capacity shift = ok s ∧ s.val ≤ 14 := by
  induction fuel generalizing shift with
  | zero =>
    have h14 : shift.val = 14 := by omega
    unfold output.shift_for_loop
    have hnb : 32 ≤ System.Platform.numBits := by
      rcases System.Platform.numBits_eq with e | e <;> [rw [e]; (rw [e]; decide)]
    obtain ⟨i, hi, -⟩ := ok_of_spec (UScalar.ShiftLeft_spec (x := 65535#usize) (y := shift)
      (UScalar.size .Usize) (by simp [UScalarTy.numBits]; omega) rfl)
    have hlt : ¬ (shift < 14#u8) := fun h => by have : shift.val < (14#u8).val := h; simp at this; omega
    exact ⟨shift, by simp [hi, hlt], hsh⟩
  | succ fuel ih =>
    unfold output.shift_for_loop
    have hnb : 32 ≤ System.Platform.numBits := by
      rcases System.Platform.numBits_eq with e | e <;> [rw [e]; (rw [e]; decide)]
    obtain ⟨i, hi, -⟩ := ok_of_spec (UScalar.ShiftLeft_spec (x := 65535#usize) (y := shift)
      (UScalar.size .Usize) (by simp [UScalarTy.numBits]; omega) rfl)
    rw [hi, bind_ok]
    by_cases hcond : (shift < 14#u8) && (i < capacity)
    · simp only [hcond, ↓reduceIte]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      have hlt14 : shift.val < 14 := hcond.1
      have hmax8 : UScalar.max UScalarTy.U8 = 255 := by rw [UScalar.max_def]; simp [UScalarTy.numBits]
      obtain ⟨shift1, hsh1, hsh1v⟩ := ok_of_spec
        (UScalar.add_spec (x := shift) (y := 1#u8) (by rw [hmax8]; change shift.val + 1 ≤ 255; omega))
      have h1v : (1#u8).val = 1 := rfl
      rw [hsh1, bind_ok]
      exact ih shift1 (by omega) (by omega)
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      exact ⟨shift, rfl, hsh⟩

private theorem congestion_opened_ok (mss iss : U64) (repair : congestion.Repair)
    (hmss : mss.val ≤ 65535) (hiss_lo : seq.CYCLE.val ≤ iss.val) (hiss_hi : iss.val < seq.LIMIT.val) :
    ∃ cg : congestion.Congestion, congestion.Congestion.opened mss iss repair = ok cg ∧
      CongestionWf cg congestion.Cubic.INITIAL ∧
      cg.mss = mss ∧ cg.recover = iss ∧ cg.repair = repair ∧
      cg.recovery = congestion.Recovery.None ∧ cg.duplicate_acks = 0#u64 ∧
      cg.ssthresh.val = 1073725440 ∧
      cg.cwnd.val = (if mss.val > 2190 then 2 * mss.val else if mss.val > 1095 then 3 * mss.val else 4 * mss.val) := by
  have hmax : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
    rw [UScalar.max_def]; simp [UScalarTy.numBits]
  have hlw : congestion.LARGEST_WINDOW = ok 1073725440#u64 := by
    unfold congestion.LARGEST_WINDOW; rfl
  have hiw : ∃ iw : U64, congestion.initial_window mss = ok iw ∧
      iw.val = (if mss.val > 2190 then 2 * mss.val else if mss.val > 1095 then 3 * mss.val else 4 * mss.val) := by
    unfold congestion.initial_window
    by_cases h1 : mss > 2190#u64
    · have h1v : mss.val > 2190 := h1
      obtain ⟨iw, hiw, hiwv⟩ := ok_of_spec (UScalar.mul_spec (x := 2#u64) (y := mss) (by rw [hmax]; change 2 * mss.val ≤ _; omega))
      exact ⟨iw, by simp [h1, hiw], by simp [h1v, hiwv]⟩
    · have h1v : ¬ (mss.val > 2190) := h1
      by_cases h2 : mss > 1095#u64
      · have h2v : mss.val > 1095 := h2
        obtain ⟨iw, hiw, hiwv⟩ := ok_of_spec (UScalar.mul_spec (x := 3#u64) (y := mss) (by rw [hmax]; change 3 * mss.val ≤ _; omega))
        exact ⟨iw, by simp [h1, h2, hiw], by simp [h1v, h2v, hiwv]⟩
      · have h2v : ¬ (mss.val > 1095) := h2
        obtain ⟨iw, hiw, hiwv⟩ := ok_of_spec (UScalar.mul_spec (x := 4#u64) (y := mss) (by rw [hmax]; change 4 * mss.val ≤ _; omega))
        exact ⟨iw, by simp [h1, h2, hiw], by simp [h1v, h2v, hiwv]⟩
  obtain ⟨iw, hiw, hiwv⟩ := hiw
  unfold congestion.Congestion.opened congestion.Congestion.new
  rw [hiw, bind_ok, hlw, bind_ok, bind_ok]
  exact ⟨{
      cwnd := iw, ssthresh := 1073725440#u64, mss := mss, duplicate_acks := 0#u64,
      recovery := congestion.Recovery.None, round_end := 0#u64, recover := iss, repair := repair },
    rfl, ⟨hmss, hiss_lo, hiss_hi⟩, rfl, rfl, rfl, rfl, rfl, rfl, hiwv⟩

private theorem offer_window_fresh_ok (lwB : PoolProofs.Lawful iR iM) (c : conn.Conn B E)
    (hlen0 : c.recv.buffer.len = 0#usize)
    (heq : c.recv.edge = c.recv.next)
    (hnext : c.recv.next.val < 2 ^ 34)
    (hsh : c.agreed.receive_shift.val ≤ 14) :
    ∃ edge : U64,
      arrive.Conn.offer_window iR iM eR eM c = ok { c with recv := { c.recv with edge := edge } } ∧
      c.recv.next.val ≤ edge.val ∧
      edge.val - c.recv.next.val ≤ 1073725440 ∧
      edge.val < seq.LIMIT.val - 1 ∧
      edge.val - c.recv.next.val ≤ 65535 * 2 ^ c.agreed.receive_shift.val ∧
      edge.val - c.recv.next.val ≤ (lwB.view c.recv.buffer.storage).length := by
  have hmax64 : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
    rw [UScalar.max_def]; simp [UScalarTy.numBits]
  have hlim : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
  have hwo : ∃ wo : U64, conn.Conn.window_offered iR iM eR eM c = ok wo ∧
      wo.val ≤ (lwB.view c.recv.buffer.storage).length := by
    unfold conn.Conn.window_offered conn.Conn.receive_window seq.sub0
    rw [heq]
    have hsub0 : core.num.U64.saturating_sub c.recv.next c.recv.next = 0#u64 := by
      apply UScalar.eq_of_val_eq
      simp only [core.num.U64.saturating_sub, UScalar.saturating_sub, UScalar.val, BitVec.toNat_ofNat]
      change (c.recv.next.val - c.recv.next.val) % 2 ^ 64 = 0
      simp
    rw [hsub0, bind_ok]
    unfold conn.Conn.room ring.Ring.room
    rw [lwB.as_ref, bind_ok, hlen0]
    set sl := lwB.view c.recv.buffer.storage
    obtain ⟨rm, hrm, hrmv⟩ := ok_of_spec (UScalar.sub_spec (x := Slice.len sl) (y := 0#usize) (Nat.zero_le _))
    rw [hrm, bind_ok, bind_ok]
    by_cases hreq : (UScalar.cast .U64 rm : U64) = 0#u64
    · exact ⟨0#u64, by simp only [hreq, ↓reduceIte], Nat.zero_le _⟩
    · simp only [hreq, ↓reduceIte]
      unfold conn.Conn.update_step ring.Ring.capacity
      have hsl : lwB.view c.recv.buffer.storage = sl := rfl
      rw [lwB.as_ref, bind_ok, hsl, bind_ok]
      obtain ⟨q, hq, -⟩ := UScalar.div_spec (x := Slice.len sl) (y := 2#usize) (by decide)
      obtain ⟨ustep, hustep, -⟩ := min64_spec (UScalar.cast .U64 q) c.agreed.send_mss
      rw [hq, bind_ok, lift, bind_ok, hustep, bind_ok]
      obtain ⟨kadd, hkadd, -⟩ := ok_of_spec (UScalar.add_spec (x := 0#u64) (y := ustep)
        (by rw [hmax64]; have hb := ustep.hBounds; change ustep.val < 2 ^ 64 at hb; change 0 + ustep.val ≤ _; omega))
      rw [hkadd, bind_ok]
      by_cases hge : UScalar.cast .U64 rm ≥ kadd
      · simp only [hge, ↓reduceIte]
        have hsh31 : (1#u64 <<< 31#i32) = ok 2147483648#u64 := rfl
        have hlsub : (seq.LIMIT - 2147483648#u64) = ok 4611686016279904256#u64 := by unfold seq.LIMIT; rfl
        rw [hsh31, bind_ok, hlsub, bind_ok]
        have hlt_lim : ¬ (c.recv.next ≥ 4611686016279904256#u64) := fun h => by
          have : 4611686016279904256 ≤ c.recv.next.val := h; omega
        refine ⟨UScalar.cast .U64 rm, by simp [hlt_lim], ?_⟩
        rw [UScalar.cast_val_eq]
        have hrm_le : rm.val ≤ sl.length := by have := Slice.len_val sl; omega
        exact Nat.le_trans (Nat.mod_le _ _) hrm_le
      · exact ⟨0#u64, by simp [hge], Nat.zero_le _⟩
  obtain ⟨wo, hwo, hwo_le⟩ := hwo
  unfold arrive.Conn.offer_window
  rw [hwo, bind_ok]
  obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (UScalar.ShiftRight_spec (x := wo) (y := c.agreed.receive_shift)
    (by simp [UScalarTy.numBits]; omega))
  obtain ⟨fld, hfld, hfldv⟩ := min64_spec i1 65535#u64
  have hfld_le : fld.val ≤ 65535 := by have : (65535#u64).val = 65535 := rfl; omega
  obtain ⟨i2, hi2, hi2v, -⟩ := ok_of_spec (UScalar.ShiftLeft_spec (x := fld) (y := c.agreed.receive_shift)
    (UScalar.size .U64) (by simp [UScalarTy.numBits]; omega) rfl)
  have hsz : UScalar.size UScalarTy.U64 = 18446744073709551616 := by
    rw [UScalar.size_def]; simp [UScalarTy.numBits]
  have hpow : 2 ^ c.agreed.receive_shift.val ≤ 2 ^ 14 := Nat.pow_le_pow_right (by omega) hsh
  have hi2_eq : i2.val = fld.val * 2 ^ c.agreed.receive_shift.val := by
    rw [hi2v, Nat.shiftLeft_eq, hsz]
    have hprod : fld.val * 2 ^ c.agreed.receive_shift.val ≤ 65535 * 2 ^ 14 := Nat.mul_le_mul hfld_le hpow
    exact Nat.mod_eq_of_lt (by omega)
  have hi2_le : i2.val ≤ 1073725440 := by
    have hprod : fld.val * 2 ^ c.agreed.receive_shift.val ≤ 65535 * 2 ^ 14 := Nat.mul_le_mul hfld_le hpow
    omega
  have hi2_shift : i2.val ≤ 65535 * 2 ^ c.agreed.receive_shift.val := by
    rw [hi2_eq]; exact Nat.mul_le_mul_right _ hfld_le
  have hi2_cap : i2.val ≤ (lwB.view c.recv.buffer.storage).length := by
    have hfld_i1 : fld.val ≤ i1.val := by omega
    have hi1_eq : i1.val = wo.val / 2 ^ c.agreed.receive_shift.val := by
      rw [hi1v.1, Nat.shiftRight_eq_div_pow]
    have h1 : fld.val * 2 ^ c.agreed.receive_shift.val ≤
        (wo.val / 2 ^ c.agreed.receive_shift.val) * 2 ^ c.agreed.receive_shift.val :=
      Nat.mul_le_mul_right _ (hi1_eq ▸ hfld_i1)
    have h2 : (wo.val / 2 ^ c.agreed.receive_shift.val) * 2 ^ c.agreed.receive_shift.val ≤ wo.val :=
      Nat.div_mul_le_self _ _
    omega
  obtain ⟨edge, hedge, hedgev⟩ := ok_of_spec (UScalar.add_spec (x := c.recv.next) (y := i2)
    (by rw [hmax64]; omega))
  rw [hi1, bind_ok, hfld, bind_ok, hi2, bind_ok, hedge, bind_ok, max64_spec, bind_ok]
  have hmax_eq : max64Val c.recv.edge edge = edge := by
    unfold max64Val; rw [heq]
    by_cases hlt : c.recv.next < edge
    · simp [hlt]
    · simp only [hlt, ↓reduceIte]
      have hng : ¬ (c.recv.next.val < edge.val) := hlt
      exact UScalar.eq_of_val_eq (by omega)
  rw [hmax_eq]
  exact ⟨edge, rfl, by omega, by omega, by omega, by omega, by omega⟩

private theorem start_sending_reset_spec (lwB : PoolProofs.Lawful iR iM) (c : conn.Conn B E)
    (hka : c.keep_alive_ms = seq.FAR) (hut : c.user_timeout_ms = seq.FAR) :
    let sl := lwB.view c.recv.buffer.storage
    ∃ shU8 : U8, ∃ cm1 : U8, ∃ cg0 : congestion.Congestion,
      user.Conn.start_sending iR iM eR eM c =
        ok { c with
          ack_owed := false,
          cold_mask := cm1,
          keep_alive_owed := conn.KeepAlive.No,
          probes_unanswered := 0#u8,
          probe_answered := conn.Answered.No,
          last_heard := c.now,
          keep_alive_from := c.now,
          outstanding_since := c.now,
          keep_alive_at := seq.FAR,
          user_timeout_at := seq.FAR,
          agreed := { c.agreed with
            send_shift := 0#u8,
            receive_shift := shU8,
            stamps := conn.Stamps.Off,
            scaling := conn.Scaling.Off,
            sack := conn.Sack.Off,
            ecn := conn.Ecn.Off },
          timers := conn.Timers.NONE,
          send := { c.send with
            iss := seq.CYCLE, una := seq.CYCLE, next := seq.CYCLE, max := seq.CYCLE, wl2 := seq.CYCLE,
            window := 0#u64, max_window := 0#u64,
            buffer := { c.send.buffer with start := 0#usize, len := 0#usize },
            fin := conn.Fin.None },
          recv := { c.recv with
            buffer := { c.recv.buffer with start := 0#usize, len := 0#usize },
            unacknowledged := 0#u8, fin := false,
            early := { c.recv.early with len := 0#usize } },
          congestion := cg0,
          rtt := { estimate := none, rto := 1000#u128, backoffs := 0#u8, short_syn_timeout := false },
          rtt_config := { granularity := 1#u64, initial_rto := 1000#u64, minimum := 1000#u64, maximum := some 60000#u64 },
          isn := conn.Isn.Due,
          reset := conn.Reset.None,
          retrans := { c.retrans with
            una_since := c.now, probe_since := seq.FAR, probe_seen := false,
            r1_advised := false, negative_advice_owed := false },
          karn := { c.karn with active := false },
          ecn := { conn.EcnState.OFF with enabled := c.ecn.enabled },
          send_cold := conn.SendCold.EMPTY,
          has_rx_ack_window := false,
          last_rx_ack_window := 0#u16,
          sacked := { c.sacked with len := 0#usize },
          recv_cold := conn.RecvCold.EMPTY,
          cc := { c.cc with cubic := congestion.Cubic.INITIAL } } ∧
      shU8.val = TcpProtoSpec.HostCalls.tcpShiftFor sl.length ∧
      shU8.val ≤ 14 ∧
      (cm1.val &&& conn.COLD_DEFERRED.val) = 0 := by
  intro sl
  have hmax64 : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
    rw [UScalar.max_def]; simp [UScalarTy.numBits]
  have hcyc : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; rfl
  have hlim : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
  have hseat0 : seq.CYCLE + core.convert.num.FromU64U32.from 0#u32 = ok seq.CYCLE := by
    have h0v : (core.convert.num.FromU64U32.from 0#u32).val = 0 := rfl
    obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.add_spec (x := seq.CYCLE)
      (y := core.convert.num.FromU64U32.from 0#u32) (by rw [hmax64, hcyc, h0v]; omega))
    have : z = seq.CYCLE := UScalar.eq_of_val_eq (by omega)
    rwa [this] at hz
  obtain ⟨shU8, hsh_ok, hsh_le⟩ := shift_for_loop_ok (Slice.len sl) 0#u8 14 (by simp) (by simp)
  have hsh_eq : shU8.val = TcpProtoSpec.HostCalls.tcpShiftFor sl.length := by
    have h1 := TcpLayerTopStart.output_shift_for_spec (Slice.len sl) shU8 hsh_ok
    rw [Slice.len_val sl] at h1; exact h1
  have hrtt_def : fictionet_core.rtt.TcpConfig.Insts.CoreDefaultDefault.default =
      ok { granularity := 1#u64, initial_rto := 1000#u64, minimum := 1000#u64, maximum := some 60000#u64 } := rfl
  have hrtt_new : fictionet_core.rtt.Tcp.new
      { granularity := 1#u64, initial_rto := 1000#u64, minimum := 1000#u64, maximum := some 60000#u64 } =
      ok { estimate := none, rto := 1000#u128, backoffs := 0#u8, short_syn_timeout := false } := by
    unfold fictionet_core.rtt.Tcp.new; simp only [lift, bind_ok]; rfl
  obtain ⟨cg0, hcg0, -⟩ := congestion_opened_ok conn.DEFAULT_MSS_V4 seq.CYCLE congestion.Repair.Partial
    (by unfold conn.DEFAULT_MSS_V4; decide) (Nat.le_refl _) (by omega)
  let c_pre_idle : conn.Conn B E := { c with
    ack_owed := false,
    cold_mask := c.cold_mask &&& ~~~conn.COLD_DEFERRED,
    keep_alive_owed := conn.KeepAlive.No,
    probes_unanswered := 0#u8,
    probe_answered := conn.Answered.No,
    last_heard := c.now,
    keep_alive_from := c.now,
    outstanding_since := c.now,
    keep_alive_at := seq.FAR,
    user_timeout_at := seq.FAR,
    agreed := { c.agreed with
      send_shift := 0#u8,
      receive_shift := shU8,
      stamps := conn.Stamps.Off,
      scaling := conn.Scaling.Off,
      sack := conn.Sack.Off,
      ecn := conn.Ecn.Off },
    timers := conn.Timers.NONE,
    send := { c.send with
      iss := seq.CYCLE, una := seq.CYCLE, next := seq.CYCLE, max := seq.CYCLE, wl2 := seq.CYCLE,
      window := 0#u64, max_window := 0#u64,
      buffer := { c.send.buffer with start := 0#usize, len := 0#usize },
      fin := conn.Fin.None },
    recv := { c.recv with
      buffer := { c.recv.buffer with start := 0#usize, len := 0#usize },
      unacknowledged := 0#u8, fin := false,
      early := { c.recv.early with len := 0#usize } },
    congestion := cg0,
    rtt := { estimate := none, rto := 1000#u128, backoffs := 0#u8, short_syn_timeout := false },
    rtt_config := { granularity := 1#u64, initial_rto := 1000#u64, minimum := 1000#u64, maximum := some 60000#u64 },
    isn := conn.Isn.Due,
    reset := conn.Reset.None,
    retrans := { c.retrans with
      una_since := c.now, probe_since := seq.FAR, probe_seen := false,
      r1_advised := false, negative_advice_owed := false },
    karn := { c.karn with active := false },
    ecn := { conn.EcnState.OFF with enabled := c.ecn.enabled },
    send_cold := conn.SendCold.EMPTY,
    has_rx_ack_window := false,
    last_rx_ack_window := 0#u16,
    sacked := { c.sacked with len := 0#usize },
    recv_cold := conn.RecvCold.EMPTY,
    cc := { c.cc with cubic := congestion.Cubic.INITIAL } }
  obtain ⟨idl0, w0, harm0, hidl0v, hw0v⟩ := arm_idle_general_spec iR iM eR eM c_pre_idle
  have hka0 : keepAliveVal c_pre_idle = seq.FAR := by unfold keepAliveVal; simp [c_pre_idle, hka]
  have hut0 : userTimeoutVal c_pre_idle = seq.FAR := by unfold userTimeoutVal; simp [c_pre_idle, hut]
  rw [hka0, hut0] at harm0 hidl0v
  have hidl0_eq : idl0 = seq.FAR := UScalar.eq_of_val_eq (by simpa using hidl0v)
  have hw0_eq : w0 = seq.FAR := UScalar.eq_of_val_eq (by rw [hw0v, hidl0_eq]; simp [c_pre_idle, conn.Timers.NONE])
  rw [hidl0_eq, hw0_eq] at harm0
  have htim_none : ({ conn.Timers.NONE with idle := seq.FAR, wake := seq.FAR } : conn.Timers) = conn.Timers.NONE := by
    simp [conn.Timers.NONE]
  have harm0' : alive.Conn.arm_idle iR iM eR eM c_pre_idle = ok c_pre_idle := by
    rw [harm0]; congr 1; simp only [c_pre_idle, htim_none]
  obtain ⟨cm1, hrcm1, hdef1, _⟩ := refresh_cold_mask_spec iR iM eR eM c_pre_idle
  have hseat_ok : ∃ sc', user.Conn.seat_iss iR iM eR eM c 0#u32 =
      ok { c with
        send := { c.send with iss := seq.CYCLE, una := seq.CYCLE, next := seq.CYCLE, max := seq.CYCLE, wl2 := seq.CYCLE },
        isn := conn.Isn.Seated,
        send_cold := sc' } := by
    unfold user.Conn.seat_iss
    rw [lift, bind_ok, hseat0, bind_ok]
    cases hu : c.send_cold.urgent_active
    · exact ⟨c.send_cold, by simp [hu]⟩
    · let u_new : U64 := core.num.U64.saturating_add (core.num.U64.saturating_add seq.CYCLE 1#u64)
        (core.num.U64.saturating_sub c.send_cold.urgent (core.num.U64.saturating_add c.send.iss 1#u64))
      refine ⟨{ c.send_cold with urgent := u_new }, ?_⟩
      simp only [hu, ↓reduceIte, lift, seq.sub0, bind_ok, u_new]
  obtain ⟨sc', hseat_run⟩ := hseat_ok
  have hrun : user.Conn.start_sending iR iM eR eM c = ok { c_pre_idle with cold_mask := cm1 } := by
    unfold user.Conn.start_sending assemble.Runs.clear ring.Ring.clear ring.Ring.capacity
    have hsl : lwB.view c.recv.buffer.storage = sl := rfl
    change Std.bind (user.Conn.seat_iss iR iM eR eM c 0#u32) _ = _
    rw [hseat_run, bind_ok, bind_ok, bind_ok, bind_ok, bind_ok, lwB.as_ref, bind_ok, hsl, bind_ok]
    unfold output.shift_for
    rw [hsh_ok, bind_ok, hrtt_def, bind_ok, hrtt_new, bind_ok, hcg0, bind_ok, lift, bind_ok, lift, bind_ok]
    unfold alive.Conn.start_idle
    change Std.bind (alive.Conn.arm_idle iR iM eR eM c_pre_idle)
      (fun c1 => conn.Conn.refresh_cold_mask iR iM eR eM c1) = _
    rw [harm0', bind_ok, hrcm1]
  have hdef_zero : (cm1.val &&& conn.COLD_DEFERRED.val) = 0 := by
    rw [hdef1]
    have h1 : (c.cold_mask &&& ~~~conn.COLD_DEFERRED).val = c.cold_mask.val &&& (~~~conn.COLD_DEFERRED).val :=
      BitVec.toNat_and c.cold_mask.bv (~~~conn.COLD_DEFERRED).bv
    have h2 : (~~~conn.COLD_DEFERRED).val &&& conn.COLD_DEFERRED.val = 0 := by
      unfold conn.COLD_DEFERRED; decide
    rw [h1, Nat.and_assoc, h2, Nat.and_zero]
  exact ⟨shU8, cm1, cg0, hrun, hsh_eq, hsh_le, hdef_zero⟩

private def optSndShift (ws : Option U8) : U8 :=
  match ws with | none => 0#u8 | some s => if s > 14#u8 then 14#u8 else s

private def optRcvShift (ws : Option U8) (sh : U8) : U8 :=
  match ws with | none => 0#u8 | some _ => sh

private def optScaling (ws : Option U8) : conn.Scaling :=
  match ws with | none => .Off | some _ => .On

private def optSack (sp : fictionet_proto_tcp.segment.Permitted) : conn.Sack :=
  match sp with | .Yes => .On | .No => .Off

private def netOursMss (net : fictionet_proto_tcp.segment.Network) : U64 :=
  match net with | .V4 _ _ => conn.MSS_V4 | .V6 _ _ => conn.MSS_V6

private def netDefMss (net : fictionet_proto_tcp.segment.Network) : U64 :=
  match net with | .V4 _ _ => conn.DEFAULT_MSS_V4 | .V6 _ _ => conn.DEFAULT_MSS_V6

private theorem agree_no_ts_spec (c : conn.Conn B E)
    (hno_ts : c.offer_timestamps = false)
    (hpath : c.send_cold.path_mss = seq.FAR)
    (hiss_lo : seq.CYCLE.val ≤ c.send.iss.val) (hiss_hi : c.send.iss.val < seq.LIMIT.val)
    (mss : Option U16) (window_scale : Option U8) (stamps : Option (U32 × U32))
    (sack_permitted : fictionet_proto_tcp.segment.Permitted) (offered_shift : U8) :
    let ours : U64 := netOursMss c.ends.network
    let defMss : U64 := netDefMss c.ends.network
    let peer : Nat := match mss with | none => defMss.val | some m => m.val
    let sendMss : Nat := min peer ours.val
    let repair : congestion.Repair := match sack_permitted with | .Yes => .Sack | .No => .Partial
    ∃ mssU64 : U64, ∃ cg : congestion.Congestion, ∃ cm2 : U8,
      arrive.Conn.agree iR iM eR eM c mss window_scale stamps sack_permitted offered_shift =
        ok { c with
          cold_mask := cm2,
          agreed := { c.agreed with
            send_mss := mssU64,
            receive_mss := ours,
            send_shift := optSndShift window_scale,
            receive_shift := optRcvShift window_scale offered_shift,
            stamps := conn.Stamps.Off,
            scaling := optScaling window_scale,
            sack := optSack sack_permitted },
          congestion := cg } ∧
      mssU64.val = sendMss ∧
      CongestionWf cg congestion.Cubic.INITIAL ∧
      cg.mss = mssU64 ∧ cg.recover = c.send.iss ∧ cg.repair = repair ∧
      cg.recovery = congestion.Recovery.None ∧ cg.duplicate_acks = 0#u64 ∧
      cg.ssthresh.val = 1073725440 ∧
      cg.cwnd.val = (if sendMss > 2190 then 2 * sendMss else if sendMss > 1095 then 3 * sendMss else 4 * sendMss) ∧
      (cm2.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
  intro ours defMss peer sendMss repair
  have hours_le : ours.val ≤ 1460 := by
    dsimp only [ours, netOursMss]; cases c.ends.network <;> simp only [conn.MSS_V4, conn.MSS_V6] <;> decide
  set peerU64 : U64 := match mss with | none => defMss | some m => UScalar.cast .U64 m
  have hpeer_v : peerU64.val = peer := by
    dsimp only [peerU64, peer]
    cases hm : mss with
    | none => rfl
    | some m =>
      have hb := m.hBounds; change m.val < 2 ^ 16 at hb
      rw [UScalar.cast_val_eq]; simp only [UScalarTy.numBits]
      exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨mssU64, hmss_min, hmss_v⟩ := min64_spec peerU64 ours
  have hmss_path : seq.min64 mssU64 c.send_cold.path_mss = ok mssU64 := by
    rw [hpath]; unfold seq.min64
    have hfar : seq.FAR.val = 18446744073709551615 := by simp [seq.FAR, core.num.U64.MAX, U64.rMax]
    have hlt : mssU64 < seq.FAR := by change mssU64.val < seq.FAR.val; omega
    simp [hlt]
  have hmss_sub0 : seq.sub0 mssU64 0#u64 = ok mssU64 := by
    unfold seq.sub0; congr 1; apply UScalar.eq_of_val_eq
    simp only [core.num.U64.saturating_sub, UScalar.saturating_sub, UScalar.val, BitVec.toNat_ofNat]
    have hb := mssU64.hBounds; change mssU64.val < 2 ^ 64 at hb
    change (mssU64.val - 0) % 2 ^ 64 = mssU64.val
    rw [Nat.sub_zero]; exact Nat.mod_eq_of_lt hb
  have hmss_eq : mssU64.val = sendMss := by rw [hmss_v, hpeer_v]
  obtain ⟨cg, hcg, hcg_wf, hcg_mss, hcg_rec, hcg_rep, hcg_ry, hcg_da, hcg_ss, hcg_cw⟩ :=
    congestion_opened_ok mssU64 c.send.iss repair (by omega) hiss_lo hiss_hi
  let c_pre_cm : conn.Conn B E := { c with
    agreed := { c.agreed with
      send_mss := mssU64,
      receive_mss := ours,
      send_shift := optSndShift window_scale,
      receive_shift := optRcvShift window_scale offered_shift,
      stamps := conn.Stamps.Off,
      scaling := optScaling window_scale,
      sack := optSack sack_permitted },
    congestion := cg }
  obtain ⟨cm2, hrcm2, hdef2, _⟩ := refresh_cold_mask_spec iR iM eR eM c_pre_cm
  have hrun : arrive.Conn.agree iR iM eR eM c mss window_scale stamps sack_permitted offered_shift =
      ok { c_pre_cm with cold_mask := cm2 } := by
    have hfin : ∀ (p : U64) (sh1 sh2 : U8) (sc : conn.Scaling),
        p = peerU64 → sh1 = optSndShift window_scale →
        sh2 = optRcvShift window_scale offered_shift → sc = optScaling window_scale →
        (do
          let (i2, s1, kr, rc, options) ←
            if c.offer_timestamps = true then
              match stamps with
              | none => ok (c.ts_recent, conn.Stamps.Off, c.karn, c.recv_cold, 0#u64)
              | some q =>
                let (value, _) := q
                ok (value, conn.Stamps.On, { c.karn with active := false },
                  { c.recv_cold with ts_recent_at := c.now }, arrive.TIMESTAMPS_LEN)
            else ok (c.ts_recent, conn.Stamps.Off, c.karn, c.recv_cold, 0#u64)
          let b ← match sack_permitted with | .No => ok false | .Yes => ok true
          let s2 ← if b = true then ok conn.Sack.On else ok conn.Sack.Off
          let i3 ← seq.min64 p ours
          let i4 ← seq.min64 i3 c.send_cold.path_mss
          let i5 ← seq.sub0 i4 options
          let b1 ← match sack_permitted with | .No => ok false | .Yes => ok true
          let r ← if b1 = true then ok congestion.Repair.Sack else ok congestion.Repair.Partial
          let c1 ← congestion.Congestion.opened i5 c.send.iss r
          conn.Conn.refresh_cold_mask iR iM eR eM
            { c with
              ts_recent := i2,
              agreed := { c.agreed with
                send_mss := i5, receive_mss := ours, send_shift := sh1, receive_shift := sh2,
                stamps := s1, scaling := sc, sack := s2 },
              congestion := c1, karn := kr, recv_cold := rc }) =
        ok { c_pre_cm with cold_mask := cm2 } := by
      rintro _ _ _ _ rfl rfl rfl rfl
      have hnt : (c.offer_timestamps = true) = False := by rw [hno_ts]; decide
      simp only [hnt, ↓reduceIte, bind_ok, uncurry_apply_pair]
      cases hs : sack_permitted with
      | No =>
        have hr1 : congestion.Repair.Partial = repair := by simp [repair, hs]
        have hs1 : conn.Sack.Off = optSack sack_permitted := by simp [optSack, hs]
        simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, hmss_min, hmss_path, hmss_sub0, hr1, hs1]
        rw [hcg, bind_ok]
        exact hrcm2
      | Yes =>
        have hr1 : congestion.Repair.Sack = repair := by simp [repair, hs]
        have hs1 : conn.Sack.On = optSack sack_permitted := by simp [optSack, hs]
        simp only [bind_ok, ↓reduceIte, hmss_min, hmss_path, hmss_sub0, hr1, hs1]
        rw [hcg, bind_ok]
        exact hrcm2
    unfold arrive.Conn.agree
    cases hnet : c.ends.network with
    | V4 _ _ =>
      have hd : conn.DEFAULT_MSS_V4 = defMss := by simp [defMss, netDefMss, hnet]
      have ho : conn.MSS_V4 = ours := by simp [ours, netOursMss, hnet]
      simp only [hnet, bind_ok, Bool.false_eq_true, ↓reduceIte, uncurry_apply_pair, hd, ho]
      rw [← hnet]
      cases hm : mss <;>
        (simp only [bind_ok];
         cases hws : window_scale with
         | none =>
           simp only [bind_ok, uncurry_apply_pair]
           exact hfin _ 0#u8 0#u8 conn.Scaling.Off (by simp [peerU64, hm])
             (by simp [optSndShift, hws]) (by simp [optRcvShift, hws]) (by simp [optScaling, hws])
         | some s =>
           by_cases h14 : s > 14#u8
           · simp only [h14, ↓reduceIte, bind_ok, uncurry_apply_pair]
             exact hfin _ 14#u8 offered_shift conn.Scaling.On (by simp [peerU64, hm])
               (by simp [optSndShift, hws, h14]) (by simp [optRcvShift, hws]) (by simp [optScaling, hws])
           · simp only [h14, ↓reduceIte, bind_ok, uncurry_apply_pair]
             exact hfin _ s offered_shift conn.Scaling.On (by simp [peerU64, hm])
               (by simp [optSndShift, hws, h14]) (by simp [optRcvShift, hws]) (by simp [optScaling, hws]))
    | V6 _ _ =>
      have hd : conn.DEFAULT_MSS_V6 = defMss := by simp [defMss, netDefMss, hnet]
      have ho : conn.MSS_V6 = ours := by simp [ours, netOursMss, hnet]
      simp only [hnet, bind_ok, ↓reduceIte, uncurry_apply_pair, hd, ho]
      rw [← hnet]
      cases hm : mss <;>
        (simp only [bind_ok];
         cases hws : window_scale with
         | none =>
           simp only [bind_ok, uncurry_apply_pair]
           exact hfin _ 0#u8 0#u8 conn.Scaling.Off (by simp [peerU64, hm])
             (by simp [optSndShift, hws]) (by simp [optRcvShift, hws]) (by simp [optScaling, hws])
         | some s =>
           by_cases h14 : s > 14#u8
           · simp only [h14, ↓reduceIte, bind_ok, uncurry_apply_pair]
             exact hfin _ 14#u8 offered_shift conn.Scaling.On (by simp [peerU64, hm])
               (by simp [optSndShift, hws, h14]) (by simp [optRcvShift, hws]) (by simp [optScaling, hws])
           · simp only [h14, ↓reduceIte, bind_ok, uncurry_apply_pair]
             exact hfin _ s offered_shift conn.Scaling.On (by simp [peerU64, hm])
               (by simp [optSndShift, hws, h14]) (by simp [optRcvShift, hws]) (by simp [optScaling, hws]))
  exact ⟨mssU64, cg, cm2, hrun, hmss_eq, hcg_wf, hcg_mss, hcg_rec, hcg_rep, hcg_ry, hcg_da, hcg_ss,
    by rw [hcg_cw, hmss_eq], hdef2⟩

private theorem accept_syn_no_ts_spec (lwB : PoolProofs.Lawful iR iM)
    (c : conn.Conn B E)
    (hka : c.keep_alive_ms = seq.FAR) (hut : c.user_timeout_ms = seq.FAR)
    (hno_ts : c.offer_timestamps = false) (hecn_off : c.ecn = conn.EcnState.OFF)
    (mss : Option U16) (window_scale : Option U8) (sack_permitted : fictionet_proto_tcp.segment.Permitted)
    (seg : arrive.Seg) (ends : conn.Ends) (now : U64) :
    let cap := (lwB.view c.recv.buffer.storage).length
    let sh := TcpProtoSpec.HostCalls.tcpShiftFor cap
    let ours : U64 := netOursMss ends.network
    let defMss : U64 := netDefMss ends.network
    let peer : Nat := match mss with | none => defMss.val | some m => m.val
    let sendMss : Nat := min peer ours.val
    ∃ txSum txMaxLen shU8 mssU64 cg cm3 irsU64 nxtU64 edge,
      user.Conn.accept_syn iR iM eR eM c mss window_scale sack_permitted seg ends now =
        ok { c with
          state := conn.State.SynReceived,
          owes := true,
          ack_owed := false,
          changed := true,
          keep_alive_owed := conn.KeepAlive.No,
          cold_mask := cm3,
          now := now,
          last_ack_sent := nxtU64,
          ends := ends,
          tx_base_sum := txSum,
          tx_max_len := txMaxLen,
          agreed := { c.agreed with
            send_mss := mssU64,
            receive_mss := ours,
            send_shift := optSndShift window_scale,
            receive_shift := optRcvShift window_scale shU8,
            stamps := conn.Stamps.Off,
            scaling := optScaling window_scale,
            sack := optSack sack_permitted,
            ecn := conn.Ecn.Off },
          timers := conn.Timers.NONE,
          send := { c.send with
            iss := seq.CYCLE, una := seq.CYCLE, next := seq.CYCLE, max := seq.CYCLE, wl2 := seq.CYCLE,
            window := core.convert.num.FromU64U16.from seg.window,
            max_window := 0#u64,
            wl1 := irsU64,
            buffer := { c.send.buffer with start := 0#usize, len := 0#usize },
            fin := conn.Fin.None },
          recv := { c.recv with
            irs := irsU64,
            next := nxtU64,
            edge := edge,
            urgent := nxtU64,
            buffer := { c.recv.buffer with start := 0#usize, len := 0#usize },
            unacknowledged := 0#u8,
            fin := false,
            early := { c.recv.early with len := 0#usize } },
          congestion := cg,
          rtt := { estimate := none, rto := 1000#u128, backoffs := 0#u8, short_syn_timeout := false },
          rtt_config := { granularity := 1#u64, initial_rto := 1000#u64, minimum := 1000#u64, maximum := some 60000#u64 },
          isn := conn.Isn.Due,
          probes_unanswered := 0#u8,
          probe_answered := conn.Answered.No,
          reset := conn.Reset.None,
          last_heard := now,
          keep_alive_from := now,
          outstanding_since := now,
          keep_alive_at := seq.FAR,
          user_timeout_at := seq.FAR,
          retrans := { c.retrans with
            una_since := now, probe_since := seq.FAR, probe_seen := false,
            r1_advised := false, negative_advice_owed := false },
          karn := { c.karn with active := false },
          ecn := conn.EcnState.OFF,
          send_cold := conn.SendCold.EMPTY,
          has_rx_ack_window := false,
          last_rx_ack_window := 0#u16,
          sacked := { c.sacked with len := 0#usize },
          recv_cold := { conn.RecvCold.EMPTY with consumed := nxtU64 },
          cc := { c.cc with cubic := congestion.Cubic.INITIAL } } ∧
      (∃ pc, fictionet_proto_tcp.segment.pseudo_const ends.network = ok pc ∧
        txSum.val = pc.val + ends.local_port.val + ends.remote_port.val) ∧
      fictionet_proto_tcp.segment.max_segment_len ends.network = ok txMaxLen ∧
      shU8.val = sh ∧ shU8.val ≤ 14 ∧
      mssU64.val = sendMss ∧
      CongestionWf cg congestion.Cubic.INITIAL ∧
      cg.mss = mssU64 ∧ cg.recover = seq.CYCLE ∧
      cg.recovery = congestion.Recovery.None ∧ cg.duplicate_acks = 0#u64 ∧
      cg.ssthresh.val = 1073725440 ∧
      cg.cwnd.val = (if sendMss > 2190 then 2 * sendMss else if sendMss > 1095 then 3 * sendMss else 4 * sendMss) ∧
      irsU64.val = seq.CYCLE.val + seg.seq.val ∧
      nxtU64.val = seq.CYCLE.val + seg.seq.val + 1 ∧
      nxtU64.val ≤ edge.val ∧
      edge.val - nxtU64.val ≤ 1073725440 ∧
      edge.val < seq.LIMIT.val - 1 ∧
      edge.val - nxtU64.val ≤ 65535 * 2 ^ (optRcvShift window_scale shU8).val ∧
      edge.val - nxtU64.val ≤ cap ∧
      (cm3.val &&& conn.COLD_DEFERRED.val) = 0 := by
  intro cap sh ours defMss peer sendMss
  have hmax64 : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
    rw [UScalar.max_def]; simp [UScalarTy.numBits]
  have hcyc : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; rfl
  have hlim : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
  obtain ⟨pc, hpc, hpcv⟩ := pseudo_const_ok ends.network
  have hlpv : (core.convert.num.FromU64U16.from ends.local_port).val = ends.local_port.val := by
    have hb := ends.local_port.hBounds; change ends.local_port.val < 2 ^ 16 at hb
    change (BitVec.setWidth 64 ends.local_port.bv).toNat = ends.local_port.bv.toNat
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  have hrpv : (core.convert.num.FromU64U16.from ends.remote_port).val = ends.remote_port.val := by
    have hb := ends.remote_port.hBounds; change ends.remote_port.val < 2 ^ 16 at hb
    change (BitVec.setWidth 64 ends.remote_port.bv).toNat = ends.remote_port.bv.toNat
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  have hlp_lt : ends.local_port.val < 65536 := ends.local_port.hBounds
  have hrp_lt : ends.remote_port.val < 65536 := ends.remote_port.hBounds
  obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (UScalar.add_spec (x := pc)
    (y := core.convert.num.FromU64U16.from ends.local_port) (by rw [hmax64, hlpv]; omega))
  obtain ⟨txSum, htxSum, htxSumv⟩ := ok_of_spec (UScalar.add_spec (x := i2)
    (y := core.convert.num.FromU64U16.from ends.remote_port) (by rw [hmax64, hi2v, hlpv, hrpv]; omega))
  obtain ⟨txMaxLen, htxMaxLen⟩ : ∃ ml, fictionet_proto_tcp.segment.max_segment_len ends.network = ok ml := by
    cases ends.network <;> simp [fictionet_proto_tcp.segment.max_segment_len]
  have hseqv : (core.convert.num.FromU64U32.from seg.seq).val = seg.seq.val := by
    have hb := seg.seq.hBounds; change seg.seq.val < 2 ^ 32 at hb
    change (BitVec.setWidth 64 seg.seq.bv).toNat = seg.seq.bv.toNat
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  have hseq_lt : seg.seq.val < 2 ^ 32 := seg.seq.hBounds
  obtain ⟨irsU64, hirs, hirsv⟩ := ok_of_spec (UScalar.add_spec (x := seq.CYCLE)
    (y := core.convert.num.FromU64U32.from seg.seq) (by rw [hmax64, hcyc, hseqv]; omega))
  obtain ⟨nxtU64, hnxt, hnxtv⟩ := ok_of_spec (UScalar.add_spec (x := irsU64) (y := 1#u64)
    (by rw [hmax64, hirsv, hcyc, hseqv]; change _ + 1 ≤ _; omega))
  let c1 : conn.Conn B E := { c with owes := true, ends := ends, tx_base_sum := txSum, tx_max_len := txMaxLen, now := now }
  obtain ⟨shU8, cm1, cg0, hss_ok, hsh_eq, hsh_le, hdef1_zero⟩ :=
    start_sending_reset_spec iR iM eR eM lwB c1 hka hut
  have hecn_id : ({ conn.EcnState.OFF with enabled := c.ecn.enabled } : conn.EcnState) = conn.EcnState.OFF := by
    rw [hecn_off]
  let c2 : conn.Conn B E := { c with
    owes := true, ack_owed := false, keep_alive_owed := conn.KeepAlive.No,
    cold_mask := cm1, now := now, last_ack_sent := nxtU64,
    ends := ends, tx_base_sum := txSum, tx_max_len := txMaxLen,
    agreed := { c.agreed with
      send_shift := 0#u8, receive_shift := shU8,
      stamps := conn.Stamps.Off, scaling := conn.Scaling.Off, sack := conn.Sack.Off, ecn := conn.Ecn.Off },
    timers := conn.Timers.NONE,
    send := { c.send with
      iss := seq.CYCLE, una := seq.CYCLE, next := seq.CYCLE, max := seq.CYCLE, wl2 := seq.CYCLE,
      window := 0#u64, max_window := 0#u64,
      buffer := { c.send.buffer with start := 0#usize, len := 0#usize }, fin := conn.Fin.None },
    recv := { c.recv with
      irs := irsU64, next := nxtU64, edge := nxtU64, urgent := nxtU64,
      buffer := { c.recv.buffer with start := 0#usize, len := 0#usize },
      unacknowledged := 0#u8, fin := false, early := { c.recv.early with len := 0#usize } },
    congestion := cg0,
    rtt := { estimate := none, rto := 1000#u128, backoffs := 0#u8, short_syn_timeout := false },
    rtt_config := { granularity := 1#u64, initial_rto := 1000#u64, minimum := 1000#u64, maximum := some 60000#u64 },
    isn := conn.Isn.Due, probes_unanswered := 0#u8, probe_answered := conn.Answered.No, reset := conn.Reset.None,
    last_heard := now, keep_alive_from := now, outstanding_since := now,
    keep_alive_at := seq.FAR, user_timeout_at := seq.FAR,
    retrans := { c.retrans with
      una_since := now, probe_since := seq.FAR, probe_seen := false,
      r1_advised := false, negative_advice_owed := false },
    karn := { c.karn with active := false }, ecn := conn.EcnState.OFF,
    send_cold := conn.SendCold.EMPTY, has_rx_ack_window := false, last_rx_ack_window := 0#u16,
    sacked := { c.sacked with len := 0#usize },
    recv_cold := { conn.RecvCold.EMPTY with consumed := nxtU64 },
    cc := { c.cc with cubic := congestion.Cubic.INITIAL } }
  obtain ⟨mssU64, cg, cm2, hagree_ok, hmss_eq, hcg_wf, hcg_mss, hcg_rec, _, hcg_ry, hcg_da, hcg_ss, hcg_cw, hdef2⟩ :=
    agree_no_ts_spec iR iM eR eM c2 hno_ts (by simp [c2, conn.SendCold.EMPTY]) (Nat.le_refl _)
      (by change seq.CYCLE.val < seq.LIMIT.val; omega)
      mss window_scale seg.stamps sack_permitted shU8
  let c3 : conn.Conn B E := { c2 with
    state := conn.State.SynReceived,
    cold_mask := cm2,
    agreed := { c.agreed with
      send_mss := mssU64, receive_mss := ours,
      send_shift := optSndShift window_scale, receive_shift := optRcvShift window_scale shU8,
      stamps := conn.Stamps.Off, scaling := optScaling window_scale,
      sack := optSack sack_permitted, ecn := conn.Ecn.Off },
    send := { c2.send with
      window := core.convert.num.FromU64U16.from seg.window,
      max_window := 0#u64,
      wl1 := irsU64 },
    congestion := cg }
  obtain ⟨cm3, hrcm3, hdef3, _⟩ := refresh_cold_mask_spec iR iM eR eM c3
  let c4 : conn.Conn B E := { c3 with cold_mask := cm3 }
  have hrcvSh_le : (optRcvShift window_scale shU8).val ≤ 14 := by
    unfold optRcvShift; cases window_scale with | none => simp | some _ => exact hsh_le
  have hnxt_lt34 : nxtU64.val < 2 ^ 34 := by
    have h1v : (1#u64).val = 1 := rfl; omega
  obtain ⟨edge, hedge_ok, hedge_ge, hedge_diff, hedge_lim, hedge_sh, hedge_cap⟩ :=
    offer_window_fresh_ok iR iM eR eM lwB c4 rfl rfl hnxt_lt34 hrcvSh_le
  let c_out : conn.Conn B E := { c4 with recv := { c2.recv with edge := edge }, changed := true }
  have hrun : user.Conn.accept_syn iR iM eR eM c mss window_scale sack_permitted seg ends now = ok c_out := by
    unfold user.Conn.accept_syn
    rw [hpc, bind_ok, lift, bind_ok, hi2, bind_ok, lift, bind_ok, htxSum, bind_ok, htxMaxLen, bind_ok]
    change Std.bind (user.Conn.start_sending iR iM eR eM c1) _ = _
    have hcap_ok : ring.Ring.capacity iR iM { c.recv.buffer with start := 0#usize, len := 0#usize } =
        ok (Slice.len (lwB.view c.recv.buffer.storage)) := by
      unfold ring.Ring.capacity; rw [lwB.as_ref, bind_ok]
    have hsf_ok : output.shift_for (Slice.len (lwB.view c.recv.buffer.storage)) = ok shU8 := by
      unfold output.shift_for
      obtain ⟨sh2, hsh2_ok, _⟩ :=
        shift_for_loop_ok (Slice.len (lwB.view c.recv.buffer.storage)) 0#u8 14 (by simp) (by simp)
      have hsh2_eq := TcpLayerTopStart.output_shift_for_spec (Slice.len (lwB.view c.recv.buffer.storage)) sh2 hsh2_ok
      rw [Slice.len_val] at hsh2_eq
      have hEq : sh2 = shU8 := UScalar.eq_of_val_eq (hsh2_eq.trans hsh_eq.symm)
      rw [hsh2_ok, hEq]
    rw [hss_ok, bind_ok, hcap_ok, bind_ok, hsf_ok, bind_ok, lift, bind_ok, hirs, bind_ok, hnxt, bind_ok]
    have hss_eq : ({ c1 with
      ack_owed := false, cold_mask := cm1, keep_alive_owed := conn.KeepAlive.No,
      probes_unanswered := 0#u8, probe_answered := conn.Answered.No,
      last_heard := now, keep_alive_from := now, outstanding_since := now,
      keep_alive_at := seq.FAR, user_timeout_at := seq.FAR,
      agreed := c2.agreed, timers := conn.Timers.NONE, send := c2.send,
      recv := c2.recv, congestion := cg0, rtt := c2.rtt, rtt_config := c2.rtt_config,
      isn := conn.Isn.Due, reset := conn.Reset.None, retrans := c2.retrans, karn := c2.karn,
      ecn := { conn.EcnState.OFF with enabled := c.ecn.enabled },
      send_cold := conn.SendCold.EMPTY, has_rx_ack_window := false, last_rx_ack_window := 0#u16,
      sacked := c2.sacked,
      recv_cold := c2.recv_cold, last_ack_sent := nxtU64, cc := c2.cc } : conn.Conn B E) = c2 := by
      simp only [c1, c2, hecn_id]
    change Std.bind (arrive.Conn.agree iR iM eR eM _ mss window_scale seg.stamps sack_permitted shU8) _ = _
    rw [hss_eq, hagree_ok, bind_ok]
    have hecn_en : c2.ecn.enabled = conn.Ecn.Off := by simp [c2, conn.EcnState.OFF]
    simp only [hecn_en, bind_ok, arrive_has_spec, Bool.false_and, Bool.false_eq_true, ↓reduceIte, lift]
    change Std.bind (conn.Conn.refresh_cold_mask iR iM eR eM c3) _ = _
    rw [hrcm3, bind_ok]
    change Std.bind (arrive.Conn.offer_window iR iM eR eM c4) _ = _
    rw [hedge_ok, bind_ok]
  have hdef_zero : (cm3.val &&& conn.COLD_DEFERRED.val) = 0 := by
    rw [hdef3, hdef2]; exact hdef1_zero
  exact ⟨txSum, txMaxLen, shU8, mssU64, cg, cm3, irsU64, nxtU64, edge,
    hrun, ⟨pc, hpc, by omega⟩, htxMaxLen, hsh_eq, hsh_le, hmss_eq, hcg_wf, hcg_mss, hcg_rec,
    hcg_ry, hcg_da, hcg_ss, hcg_cw, by omega, by have h1v : (1#u64).val = 1 := rfl; omega,
    hedge_ge, hedge_diff, hedge_lim, hedge_sh, hedge_cap, hdef_zero⟩

/-- Total, named-projection specification of `arrive.Conn.reopen_from_time_wait`
(RFC 6191 §2 / RFC 9293 §3.6.1 MAY-2). -/
theorem reopen_from_time_wait_frame_spec (lwB : PoolProofs.Lawful iR iM)
    (c : conn.Conn B E) (decoded : fictionet_proto_tcp.segment.Decoded)
    (seg : arrive.Seg) (ends : conn.Ends) (now : U64) :
    let cap := (lwB.view c.recv.buffer.storage).length
    let sh := TcpProtoSpec.HostCalls.tcpShiftFor cap
    let ours : U64 := match ends.network with | .V4 _ _ => conn.MSS_V4 | .V6 _ _ => conn.MSS_V6
    let defMss : U64 := match ends.network with | .V4 _ _ => conn.DEFAULT_MSS_V4 | .V6 _ _ => conn.DEFAULT_MSS_V6
    let peer : Nat := match decoded.options.mss with | none => defMss.val | some m => m.val
    let sendMss : Nat := min peer ours.val
    let sndShift : Nat := match decoded.options.window_scale with | none => 0 | some s => min s.val 14
    let rcvShift : Nat := match decoded.options.window_scale with | none => 0 | some _ => sh
    ∃ c', arrive.Conn.reopen_from_time_wait iR iM eR eM c decoded seg ends now = ok c' ∧
      c'.state = conn.State.SynReceived ∧
      c'.owes = true ∧ c'.ack_owed = false ∧ c'.changed = true ∧
      c'.ends = ends ∧ c'.now = now ∧ c'.generation = c.generation ∧ c'.bound = c.bound ∧
      c'.opened = conn.Opened.Active ∧ c'.isn = conn.Isn.Due ∧
      c'.reset = conn.Reset.None ∧ c'.timers = conn.Timers.NONE ∧
      c'.nagle = conn.Nagle.On ∧ c'.idle = conn.Idle.Off ∧ c'.ack_delay_ms = 0#u64 ∧
      c'.keep_alive_ms = seq.FAR ∧ c'.user_timeout_ms = seq.FAR ∧
      c'.keep_alive_at = seq.FAR ∧ c'.user_timeout_at = seq.FAR ∧
      c'.keep_alive_owed = conn.KeepAlive.No ∧
      c'.retrans.r2_ms = conn.RetransLimits.DEFAULT.r2_ms ∧
      c'.retrans.r1_advised = false ∧ c'.retrans.negative_advice_owed = false ∧
      c'.retrans.una_since = now ∧
      c'.retrans.probe_since = seq.FAR ∧ c'.retrans.probe_seen = false ∧
      c'.tos = 0#u8 ∧ c'.hop_limit = none ∧
      c'.reports = { c.reports with enabled := conn.ReportSwitch.On } ∧
      c'.challenge = conn.ChallengeLimit.DEFAULT ∧
      c'.ecn = conn.EcnState.OFF ∧ c'.cc = conn.Cc.DEFAULT ∧
      c'.offer_timestamps = false ∧
      c'.send.iss = seq.CYCLE ∧ c'.send.una = seq.CYCLE ∧
      c'.send.next = seq.CYCLE ∧ c'.send.max = seq.CYCLE ∧ c'.send.wl2 = seq.CYCLE ∧
      c'.send.window.val = seg.window.val ∧ c'.send.max_window = 0#u64 ∧
      c'.send.wl1.val = seq.CYCLE.val + seg.seq.val ∧
      c'.send.fin = conn.Fin.None ∧
      c'.send.buffer = { c.send.buffer with start := 0#usize, len := 0#usize } ∧
      c'.send_cold = { conn.SendCold.EMPTY with ts_offset := c.send_cold.ts_offset } ∧
      c'.sacked = { c.sacked with len := 0#usize } ∧
      c'.recv.irs.val = seq.CYCLE.val + seg.seq.val ∧
      c'.recv.next.val = seq.CYCLE.val + seg.seq.val + 1 ∧
      c'.recv.urgent = c'.recv.next ∧
      c'.recv_cold = { conn.RecvCold.EMPTY with consumed := c'.recv.next } ∧
      c'.last_ack_sent = c'.recv.next ∧
      c'.recv.fin = false ∧ c'.recv.unacknowledged = 0#u8 ∧
      c'.recv.buffer = { c.recv.buffer with start := 0#usize, len := 0#usize } ∧
      c'.recv.early = { c.recv.early with len := 0#usize } ∧
      c'.recv.next.val ≤ c'.recv.edge.val ∧
      c'.recv.edge.val - c'.recv.next.val ≤ 1073725440 ∧
      c'.recv.edge.val < seq.LIMIT.val - 1 ∧
      c'.agreed.send_mss.val = sendMss ∧
      c'.agreed.receive_mss = ours ∧
      c'.agreed.send_shift.val = sndShift ∧
      c'.agreed.receive_shift.val = rcvShift ∧
      c'.agreed.receive_shift.val ≤ 14 ∧
      c'.agreed.stamps = conn.Stamps.Off ∧
      c'.agreed.scaling = (match decoded.options.window_scale with | none => conn.Scaling.Off | some _ => conn.Scaling.On) ∧
      c'.agreed.sack = (match decoded.options.sack_permitted with | .Yes => conn.Sack.On | .No => conn.Sack.Off) ∧
      c'.agreed.ecn = conn.Ecn.Off ∧
      c'.karn = { c.karn with active := false } ∧
      c'.keep_alive_from = now ∧ c'.outstanding_since = now ∧ c'.last_heard = now ∧
      c'.probes_unanswered = 0#u8 ∧ c'.probe_answered = conn.Answered.No ∧
      TxChecksumAndMtuOk c' ∧
      CongestionWf c'.congestion c'.cc.cubic ∧
      c'.congestion.mss = c'.agreed.send_mss ∧
      c'.congestion.recover = seq.CYCLE ∧
      c'.congestion.recovery = congestion.Recovery.None ∧
      c'.congestion.duplicate_acks = 0#u64 ∧
      c'.congestion.ssthresh.val = 1073725440 ∧
      c'.congestion.cwnd.val = (if sendMss > 2190 then 2 * sendMss else if sendMss > 1095 then 3 * sendMss else 4 * sendMss) ∧
      (RttProofs.config c'.rtt_config).Valid ∧
      1000 ≤ c'.rtt_config.minimum.val ∧
      (RttProofs.tcp c'.rtt).Bounded ∧
      1000 ≤ c'.rtt.rto.val ∧ c'.rtt.rto.val ≤ 60000 ∧
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 ∧
      ColdMaskSound c' ∧
      c'.reopen = {
        from_tw := true,
        tw_at_far := false,
        prev_max := c.send.max,
        saved := {
          active := true,
          tw_at_far := c.reopen.tw_at_far,
          time_wait_at := c.timers.time_wait,
          recv_next := c.recv.next,
          recv_irs := c.recv.irs,
          recv_edge := c.recv.edge,
          recv_urgent := c.recv.urgent,
          last_ack_sent := c.last_ack_sent,
          has_rx_ack_window := c.has_rx_ack_window,
          last_rx_ack_window := c.last_rx_ack_window,
          send_fin := c.send.fin,
          send_iss := c.send.iss,
          send_max := c.send.max,
          send_max_window := c.send.max_window,
          send_window := c.send.window,
          send_wl1 := c.send.wl1,
          send_wl2 := c.send.wl2,
          cc_state := c.congestion,
          ecn := c.ecn,
          send_cold := c.send_cold,
          probe_answered := c.probe_answered,
          rtt := c.rtt,
          ts_recent := c.ts_recent,
          ts_recent_at := c.recv_cold.ts_recent_at,
          agreed := c.agreed,
          tos := c.tos,
          hop_limit := c.hop_limit,
          nagle := c.nagle,
          reports_enabled := c.reports.enabled,
          r2_ms := c.retrans.r2_ms,
          user_timeout_ms := c.user_timeout_ms,
          keep_alive_ms := c.keep_alive_ms,
          algorithm := c.cc.algorithm,
          opened := c.opened } } ∧
      c'.retrans.r1_ms = 3000#u64 ∧
      c'.retrans.r2_syn_ms = 180000#u64 ∧
      c'.has_rx_ack_window = false ∧
      c'.rtt = { estimate := none, rto := 1000#u128, backoffs := 0#u8, short_syn_timeout := false } ∧
      c'.rtt_config = { granularity := 1#u64, initial_rto := 1000#u64, minimum := 1000#u64, maximum := some 60000#u64 } ∧
      c'.recv.edge.val - c'.recv.next.val ≤ 65535 * 2 ^ rcvShift ∧
      c'.recv.edge.val - c'.recv.next.val ≤ cap := by
  intro cap sh ours defMss peer sendMss sndShift rcvShift
  let reopen0 := { c.reopen with tw_at_far := false }
  let c0 : conn.Conn B E := { c with reopen := reopen0 }
  obtain ⟨cm0, hreset, _, _⟩ := reset_settings_spec iR iM eR eM c0
  let c_rst : conn.Conn B E := { c0 with
    cold_mask := cm0,
    keep_alive_owed := conn.KeepAlive.No,
    nagle := conn.Nagle.On,
    idle := conn.Idle.Off,
    ack_delay_ms := 0#u64,
    keep_alive_ms := seq.FAR,
    user_timeout_ms := seq.FAR,
    keep_alive_at := seq.FAR,
    user_timeout_at := seq.FAR,
    retrans := conn.RetransLimits.DEFAULT,
    tos := 0#u8,
    hop_limit := none,
    reports := { c.reports with enabled := conn.ReportSwitch.On },
    challenge := conn.ChallengeLimit.DEFAULT,
    ecn := conn.EcnState.OFF,
    cc := conn.Cc.DEFAULT,
    offer_timestamps := false }
  obtain ⟨txSum, txMaxLen, shU8, mssU64, cg, cm3, irsU64, nxtU64, edge,
    hacc, hpc, hml, hsh_eq, hsh_le, hmss_eq, hcg_wf, hcg_mss, hcg_rec,
    hcg_ry, hcg_da, hcg_ss, hcg_cw, hirsv, hnxtv, hedge_ge, hedge_diff, hedge_lim, hedge_sh, hedge_cap, hdef3_zero⟩ :=
    accept_syn_no_ts_spec iR iM eR eM lwB c_rst rfl rfl rfl rfl
      decoded.options.mss decoded.options.window_scale decoded.options.sack_permitted seg ends now
  let c_acc : conn.Conn B E := { c_rst with
    state := conn.State.SynReceived,
    owes := true,
    ack_owed := false,
    changed := true,
    keep_alive_owed := conn.KeepAlive.No,
    cold_mask := cm3,
    now := now,
    last_ack_sent := nxtU64,
    ends := ends,
    tx_base_sum := txSum,
    tx_max_len := txMaxLen,
    agreed := { c_rst.agreed with
      send_mss := mssU64, receive_mss := netOursMss ends.network,
      send_shift := optSndShift decoded.options.window_scale,
      receive_shift := optRcvShift decoded.options.window_scale shU8,
      stamps := conn.Stamps.Off, scaling := optScaling decoded.options.window_scale,
      sack := optSack decoded.options.sack_permitted, ecn := conn.Ecn.Off },
    timers := conn.Timers.NONE,
    send := { c_rst.send with
      iss := seq.CYCLE, una := seq.CYCLE, next := seq.CYCLE, max := seq.CYCLE, wl2 := seq.CYCLE,
      window := core.convert.num.FromU64U16.from seg.window,
      max_window := 0#u64,
      wl1 := irsU64,
      buffer := { c_rst.send.buffer with start := 0#usize, len := 0#usize },
      fin := conn.Fin.None },
    recv := { c_rst.recv with
      irs := irsU64, next := nxtU64, edge := edge, urgent := nxtU64,
      buffer := { c_rst.recv.buffer with start := 0#usize, len := 0#usize },
      unacknowledged := 0#u8, fin := false,
      early := { c_rst.recv.early with len := 0#usize } },
    congestion := cg,
    rtt := { estimate := none, rto := 1000#u128, backoffs := 0#u8, short_syn_timeout := false },
    rtt_config := { granularity := 1#u64, initial_rto := 1000#u64, minimum := 1000#u64, maximum := some 60000#u64 },
    isn := conn.Isn.Due,
    probes_unanswered := 0#u8,
    probe_answered := conn.Answered.No,
    reset := conn.Reset.None,
    last_heard := now,
    keep_alive_from := now,
    outstanding_since := now,
    keep_alive_at := seq.FAR,
    user_timeout_at := seq.FAR,
    retrans := { c_rst.retrans with
      una_since := now, probe_since := seq.FAR, probe_seen := false,
      r1_advised := false, negative_advice_owed := false },
    karn := { c_rst.karn with active := false },
    ecn := conn.EcnState.OFF,
    send_cold := conn.SendCold.EMPTY,
    has_rx_ack_window := false,
    last_rx_ack_window := 0#u16,
    sacked := { c_rst.sacked with len := 0#usize },
    recv_cold := { conn.RecvCold.EMPTY with consumed := nxtU64 },
    cc := { c_rst.cc with cubic := congestion.Cubic.INITIAL } }
  let reopen_final := {
    c.reopen with
    from_tw := true,
    tw_at_far := false,
    prev_max := c.send.max,
    saved := {
      active := true,
      tw_at_far := c.reopen.tw_at_far,
      time_wait_at := c.timers.time_wait,
      recv_next := c.recv.next,
      recv_irs := c.recv.irs,
      recv_edge := c.recv.edge,
      recv_urgent := c.recv.urgent,
      last_ack_sent := c.last_ack_sent,
      has_rx_ack_window := c.has_rx_ack_window,
      last_rx_ack_window := c.last_rx_ack_window,
      send_fin := c.send.fin,
      send_iss := c.send.iss,
      send_max := c.send.max,
      send_max_window := c.send.max_window,
      send_window := c.send.window,
      send_wl1 := c.send.wl1,
      send_wl2 := c.send.wl2,
      cc_state := c.congestion,
      ecn := c.ecn,
      send_cold := c.send_cold,
      probe_answered := c.probe_answered,
      rtt := c.rtt,
      ts_recent := c.ts_recent,
      ts_recent_at := c.recv_cold.ts_recent_at,
      agreed := c.agreed,
      tos := c.tos,
      hop_limit := c.hop_limit,
      nagle := c.nagle,
      reports_enabled := c.reports.enabled,
      r2_ms := c.retrans.r2_ms,
      user_timeout_ms := c.user_timeout_ms,
      keep_alive_ms := c.keep_alive_ms,
      algorithm := c.cc.algorithm,
      opened := c.opened } }
  let c_pre_cm4 : conn.Conn B E := { c_acc with
    opened := conn.Opened.Active,
    send_cold := { conn.SendCold.EMPTY with ts_offset := c.send_cold.ts_offset },
    reopen := reopen_final }
  obtain ⟨cm4, hrcm4, hdef4, hcms4⟩ := refresh_cold_mask_spec iR iM eR eM c_pre_cm4
  let c_final : conn.Conn B E := { c_pre_cm4 with cold_mask := cm4 }
  have hrun : arrive.Conn.reopen_from_time_wait iR iM eR eM c decoded seg ends now = ok c_final := by
    unfold arrive.Conn.reopen_from_time_wait
    change Std.bind (user.Conn.reset_settings iR iM eR eM c0) _ = _
    rw [hreset, bind_ok]
    change Std.bind (user.Conn.accept_syn iR iM eR eM c_rst decoded.options.mss
      decoded.options.window_scale decoded.options.sack_permitted seg ends now) _ = _
    rw [hacc, bind_ok]
    exact hrcm4
  have hdef_zero : (cm4.val &&& conn.COLD_DEFERRED.val) = 0 := by
    rw [hdef4]; exact hdef3_zero
  have hwinv : (core.convert.num.FromU64U16.from seg.window).val = seg.window.val := by
    have hb := seg.window.hBounds; change seg.window.val < 2 ^ 16 at hb
    change (BitVec.setWidth 64 seg.window.bv).toNat = seg.window.bv.toNat
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  have hsndSh_v : (optSndShift decoded.options.window_scale).val = sndShift := by
    dsimp only [optSndShift, sndShift]
    cases hws : decoded.options.window_scale with
    | none => simp
    | some s =>
      by_cases h14 : s > 14#u8
      · have h14v : 14 < s.val := h14; simp only [h14, ↓reduceIte]; change 14 = min s.val 14; omega
      · have h14v : ¬ (14 < s.val) := h14; simp only [h14, ↓reduceIte]; omega
  have hrcvSh_v : (optRcvShift decoded.options.window_scale shU8).val = rcvShift := by
    dsimp only [optRcvShift, rcvShift]
    cases hws : decoded.options.window_scale with
    | none => simp
    | some _ => exact hsh_eq
  have hrcvSh_le : (optRcvShift decoded.options.window_scale shU8).val ≤ 14 := by
    dsimp only [optRcvShift]; cases decoded.options.window_scale with | none => simp | some _ => exact hsh_le
  have hscal_eq : optScaling decoded.options.window_scale =
      (match decoded.options.window_scale with | none => conn.Scaling.Off | some _ => conn.Scaling.On) := by
    unfold optScaling; cases decoded.options.window_scale <;> rfl
  have hsack_eq : optSack decoded.options.sack_permitted =
      (match decoded.options.sack_permitted with | .Yes => conn.Sack.On | .No => conn.Sack.Off) := by
    unfold optSack; cases decoded.options.sack_permitted <;> rfl
  have hours_eq : netOursMss ends.network = ours := rfl
  have hrtt_cfg_valid :
      (RttProofs.config { granularity := 1#u64, initial_rto := 1000#u64, minimum := 1000#u64, maximum := some 60000#u64 }).Valid := by
    refine ⟨by decide, by decide, by decide, ?_⟩
    intro mx hmx; simp [RttProofs.config] at hmx; subst hmx; decide
  have hrtt_bounded :
      (RttProofs.tcp { estimate := none, rto := 1000#u128, backoffs := 0#u8, short_syn_timeout := false }).Bounded := by
    have hrep : (RttProofs.config { granularity := 1#u64, initial_rto := 1000#u64, minimum := 1000#u64, maximum := some 60000#u64 }).Representable := by
      refine ⟨by decide, by decide, by decide, ?_⟩
      intro mx hmx; simp [RttProofs.config] at hmx; subst hmx; decide
    exact RttSpec.FiniteTcp.initial_bounded ⟨_, hrtt_cfg_valid⟩ hrep
  have hcc_def : c_final.cc = conn.Cc.DEFAULT := by
    simp [c_final, c_pre_cm4, c_acc, c_rst, conn.Cc.DEFAULT]
  refine ⟨c_final, hrun, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcc_def, rfl,
    rfl, rfl, rfl, rfl, rfl, hwinv, rfl, hirsv, rfl, rfl, rfl, rfl,
    hirsv, hnxtv, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    hedge_ge, hedge_diff, hedge_lim, hmss_eq, hours_eq, hsndSh_v, hrcvSh_v, hrcvSh_le, rfl, hscal_eq, hsack_eq, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl,
    ⟨hpc, hml⟩,
    hcg_wf, hcg_mss, hcg_rec, hcg_ry, hcg_da, hcg_ss,
    hcg_cw, hrtt_cfg_valid, by change 1000 ≤ (1000#u64).val; decide, hrtt_bounded,
    by change 1000 ≤ (1000#u128).val; decide, by change (1000#u128).val ≤ 60000; decide,
    hdef_zero, hcms4, rfl,
    by simp [c_final, c_pre_cm4, c_acc, c_rst, conn.RetransLimits.DEFAULT, conn.DEFAULT_R1_MS],
    by simp [c_final, c_pre_cm4, c_acc, c_rst, conn.RetransLimits.DEFAULT, conn.MIN_R2_SYN_MS],
    rfl, rfl, rfl,
    by rw [← hrcvSh_v]; exact hedge_sh, hedge_cap⟩

theorem reopen_from_time_wait_spec (lwB : PoolProofs.Lawful iR iM)
    (c : conn.Conn B E) (decoded : fictionet_proto_tcp.segment.Decoded)
    (seg : arrive.Seg) (ends : conn.Ends) (now : U64) :
    let cap := (lwB.view c.recv.buffer.storage).length
    let sh := TcpProtoSpec.HostCalls.tcpShiftFor cap
    let ours : U64 := match ends.network with | .V4 _ _ => conn.MSS_V4 | .V6 _ _ => conn.MSS_V6
    let defMss : U64 := match ends.network with | .V4 _ _ => conn.DEFAULT_MSS_V4 | .V6 _ _ => conn.DEFAULT_MSS_V6
    let peer : Nat := match decoded.options.mss with | none => defMss.val | some m => m.val
    let sendMss : Nat := min peer ours.val
    let sndShift : Nat := match decoded.options.window_scale with | none => 0 | some s => min s.val 14
    let rcvShift : Nat := match decoded.options.window_scale with | none => 0 | some _ => sh
    ∃ c', arrive.Conn.reopen_from_time_wait iR iM eR eM c decoded seg ends now = ok c' ∧
      c'.state = conn.State.SynReceived ∧
      c'.owes = true ∧ c'.ack_owed = false ∧ c'.changed = true ∧
      c'.ends = ends ∧ c'.now = now ∧ c'.generation = c.generation ∧ c'.bound = c.bound ∧
      c'.opened = conn.Opened.Active ∧ c'.isn = conn.Isn.Due ∧
      c'.reset = conn.Reset.None ∧ c'.timers = conn.Timers.NONE ∧
      c'.nagle = conn.Nagle.On ∧ c'.idle = conn.Idle.Off ∧ c'.ack_delay_ms = 0#u64 ∧
      c'.keep_alive_ms = seq.FAR ∧ c'.user_timeout_ms = seq.FAR ∧
      c'.keep_alive_at = seq.FAR ∧ c'.user_timeout_at = seq.FAR ∧
      c'.keep_alive_owed = conn.KeepAlive.No ∧
      c'.retrans.r2_ms = conn.RetransLimits.DEFAULT.r2_ms ∧
      c'.retrans.r1_advised = false ∧ c'.retrans.negative_advice_owed = false ∧
      c'.retrans.una_since = now ∧
      c'.retrans.probe_since = seq.FAR ∧ c'.retrans.probe_seen = false ∧
      c'.tos = 0#u8 ∧ c'.hop_limit = none ∧
      c'.reports = { c.reports with enabled := conn.ReportSwitch.On } ∧
      c'.challenge = conn.ChallengeLimit.DEFAULT ∧
      c'.ecn = conn.EcnState.OFF ∧ c'.cc = conn.Cc.DEFAULT ∧
      c'.offer_timestamps = false ∧
      c'.send.iss = seq.CYCLE ∧ c'.send.una = seq.CYCLE ∧
      c'.send.next = seq.CYCLE ∧ c'.send.max = seq.CYCLE ∧ c'.send.wl2 = seq.CYCLE ∧
      c'.send.window.val = seg.window.val ∧ c'.send.max_window = 0#u64 ∧
      c'.send.wl1.val = seq.CYCLE.val + seg.seq.val ∧
      c'.send.fin = conn.Fin.None ∧
      c'.send.buffer = { c.send.buffer with start := 0#usize, len := 0#usize } ∧
      c'.send_cold = { conn.SendCold.EMPTY with ts_offset := c.send_cold.ts_offset } ∧
      c'.sacked = { c.sacked with len := 0#usize } ∧
      c'.recv.irs.val = seq.CYCLE.val + seg.seq.val ∧
      c'.recv.next.val = seq.CYCLE.val + seg.seq.val + 1 ∧
      c'.recv.urgent = c'.recv.next ∧
      c'.recv_cold = { conn.RecvCold.EMPTY with consumed := c'.recv.next } ∧
      c'.last_ack_sent = c'.recv.next ∧
      c'.recv.fin = false ∧ c'.recv.unacknowledged = 0#u8 ∧
      c'.recv.buffer = { c.recv.buffer with start := 0#usize, len := 0#usize } ∧
      c'.recv.early = { c.recv.early with len := 0#usize } ∧
      c'.recv.next.val ≤ c'.recv.edge.val ∧
      c'.recv.edge.val - c'.recv.next.val ≤ 1073725440 ∧
      c'.recv.edge.val < seq.LIMIT.val - 1 ∧
      c'.agreed.send_mss.val = sendMss ∧
      c'.agreed.receive_mss = ours ∧
      c'.agreed.send_shift.val = sndShift ∧
      c'.agreed.receive_shift.val = rcvShift ∧
      c'.agreed.receive_shift.val ≤ 14 ∧
      c'.agreed.stamps = conn.Stamps.Off ∧
      c'.agreed.scaling = (match decoded.options.window_scale with | none => conn.Scaling.Off | some _ => conn.Scaling.On) ∧
      c'.agreed.sack = (match decoded.options.sack_permitted with | .Yes => conn.Sack.On | .No => conn.Sack.Off) ∧
      c'.agreed.ecn = conn.Ecn.Off ∧
      c'.karn = { c.karn with active := false } ∧
      c'.keep_alive_from = now ∧ c'.outstanding_since = now ∧ c'.last_heard = now ∧
      c'.probes_unanswered = 0#u8 ∧ c'.probe_answered = conn.Answered.No ∧
      TxChecksumAndMtuOk c' ∧
      CongestionWf c'.congestion c'.cc.cubic ∧
      c'.congestion.mss = c'.agreed.send_mss ∧
      c'.congestion.recover = seq.CYCLE ∧
      c'.congestion.recovery = congestion.Recovery.None ∧
      c'.congestion.duplicate_acks = 0#u64 ∧
      c'.congestion.ssthresh.val = 1073725440 ∧
      c'.congestion.cwnd.val = (if sendMss > 2190 then 2 * sendMss else if sendMss > 1095 then 3 * sendMss else 4 * sendMss) ∧
      (RttProofs.config c'.rtt_config).Valid ∧
      1000 ≤ c'.rtt_config.minimum.val ∧
      (RttProofs.tcp c'.rtt).Bounded ∧
      1000 ≤ c'.rtt.rto.val ∧ c'.rtt.rto.val ≤ 60000 ∧
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 ∧
      ColdMaskSound c' ∧
      c'.reopen = {
        from_tw := true,
        tw_at_far := false,
        prev_max := c.send.max,
        saved := {
          active := true,
          tw_at_far := c.reopen.tw_at_far,
          time_wait_at := c.timers.time_wait,
          recv_next := c.recv.next,
          recv_irs := c.recv.irs,
          recv_edge := c.recv.edge,
          recv_urgent := c.recv.urgent,
          last_ack_sent := c.last_ack_sent,
          has_rx_ack_window := c.has_rx_ack_window,
          last_rx_ack_window := c.last_rx_ack_window,
          send_fin := c.send.fin,
          send_iss := c.send.iss,
          send_max := c.send.max,
          send_max_window := c.send.max_window,
          send_window := c.send.window,
          send_wl1 := c.send.wl1,
          send_wl2 := c.send.wl2,
          cc_state := c.congestion,
          ecn := c.ecn,
          send_cold := c.send_cold,
          probe_answered := c.probe_answered,
          rtt := c.rtt,
          ts_recent := c.ts_recent,
          ts_recent_at := c.recv_cold.ts_recent_at,
          agreed := c.agreed,
          tos := c.tos,
          hop_limit := c.hop_limit,
          nagle := c.nagle,
          reports_enabled := c.reports.enabled,
          r2_ms := c.retrans.r2_ms,
          user_timeout_ms := c.user_timeout_ms,
          keep_alive_ms := c.keep_alive_ms,
          algorithm := c.cc.algorithm,
          opened := c.opened } } := by
  obtain ⟨c0, hrun0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
    h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28,
    h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43,
    h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h56, h57, h58,
    h59, h60, h61, h62, h63, h64, h65, h66, h67, h68, h69, h70, h71, h72, hidden1,
    hidden2, hidden3, hidden4, hidden5, hidden6, h79, h80, h81, h82, h83, h84, h85, h86, h87, h88,
    extra1, extra2, extra3, extra4, extra5, extra6, extra7⟩ :=
    reopen_from_time_wait_frame_spec iR iM eR eM lwB c decoded seg ends now
  exact ⟨c0, hrun0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
    h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28,
    h29, h30, h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43,
    h44, h45, h46, h47, h48, h49, h50, h51, h52, h53, h54, h55, h56, h57, h58,
    h59, h60, h61, h62, h63, h64, h65, h66, h67, h68, h69, h70, h71, h72, hidden1,
    hidden2, hidden3, hidden4, hidden5, hidden6, h79, h80, h81, h82, h83, h84, h85, h86, h87, h88⟩


/-- A reopened row starts with its echo cleared and keeps the old pair
for a possible restore. -/
theorem reopen_echo_negotiated (lwB : PoolProofs.Lawful iR iM)
    {c c' : conn.Conn B E} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : arrive.Seg} {ends : conn.Ends} {now : U64}
    (run : arrive.Conn.reopen_from_time_wait iR iM eR eM c decoded seg ends now = ok c')
    (echo : EchoNegotiated c.agreed c.ecn) :
    EchoRow c' := by
  obtain ⟨actual, selected, facts⟩ := reopen_from_time_wait_spec iR iM eR eM lwB c decoded seg ends now
  have same : actual = c' := Result.ok_injective (selected.symm.trans run)
  subst actual
  have clear : c'.ecn = conn.EcnState.OFF := by
    repeat (obtain ⟨_, facts⟩ := facts)
    assumption
  repeat (obtain ⟨_, facts⟩ := facts)
  constructor
  · rw [clear]
    intro owed
    exact absurd owed (by simp [conn.EcnState.OFF])
  · rw [facts]
    exact echo

/-- Reopening saves the previous incarnation's actual estimator. -/
theorem reopen_saved_rtt (lwB : PoolProofs.Lawful iR iM)
    {c c' : conn.Conn B E} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : arrive.Seg} {ends : conn.Ends} {now : U64}
    (run : arrive.Conn.reopen_from_time_wait iR iM eR eM c decoded seg ends now = ok c') :
    c'.reopen.saved.rtt = c.rtt := by
  obtain ⟨actual, selected, facts⟩ := reopen_from_time_wait_spec iR iM eR eM lwB c decoded seg ends now
  have same : actual = c' := TcpLayerScoreboard.ok_inj (selected.symm.trans run)
  subst actual
  repeat (obtain ⟨_, facts⟩ := facts)
  exact congrArg (fun state : conn.ReopenState => state.saved.rtt) facts

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls in
/-- The saved estimator keeps its old owner's prefix, excluding the SYN
that starts the new reopened incarnation. -/
theorem reopen_saved_estimate_containment (lwB : PoolProofs.Lawful iR iM)
    {c c' : conn.Conn B E} {inc prev : Inc Msg}
    {decoded : fictionet_proto_tcp.segment.Decoded} {seg : arrive.Seg} {ends : conn.Ends} {now : U64}
    (ownerPrefix : entries prev.log.dropLast = entries inc.log)
    (prior : RttSpec.Precision.ContainsEstimate (RttProofs.tcp c.rtt).estimate
      (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).estimate)
    (agreed : prev.agreed = inc.agreed)
    (run : arrive.Conn.reopen_from_time_wait iR iM eR eM c decoded seg ends now = ok c') :
    RttSpec.Precision.ContainsEstimate (RttProofs.tcp c'.reopen.saved.rtt).estimate
      (rtoAfter tcpEndpointConfig.rto prev.agreed (entries prev.log.dropLast)).estimate := by
  rw [reopen_saved_rtt iR iM eR eM lwB run, ownerPrefix, agreed]
  exact prior

#print axioms reopen_saved_rtt
#print axioms reopen_saved_estimate_containment

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls in
theorem reopen_saved_path_room
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c' : conn.Conn B E}
    {inc prev : Inc Msg} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : arrive.Seg} {ends : conn.Ends} {now : U64}
    (matched : RowMatchesInc lwB lwE l nm c inc)
    (protoPrefix : prev.proto.dropLast = inc.proto)
    (run : arrive.Conn.reopen_from_time_wait iR iM eR eM c decoded seg ends now = ok c') :
    c'.reopen.from_tw = true ∧ c'.reopen.saved.active = true ∧
      ∀ e ∈ prev.proto.dropLast, ∀ t n,
        (e = .pathMtuReduced t n ∨ e = .pathMtuConfirmed t n) →
          fixedHeaderLen + 12 ≤ n := by
  obtain ⟨got, gotRun, facts⟩ := reopen_from_time_wait_spec iR iM eR eM lwB c decoded seg ends now
  have same : got = c' := TcpLayerScoreboard.ok_inj (gotRun.symm.trans run)
  subst got
  repeat (obtain ⟨_, facts⟩ := facts)
  refine ⟨congrArg conn.ReopenState.from_tw facts, congrArg (fun r => r.saved.active) facts, ?_⟩
  rw [protoPrefix]
  exact matched.path_room


end conn

/-- Successful host initialization clears both echo fields in every occupied row. -/
theorem tcp_new_rows_echo {M B E R O : Type} {mem : memory.Memory M B E R O}
    (rowLaw : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    {config : memory.Config} {arenas : memory.Arenas M B E R O} {key : Std.Array U8 32#usize}
    {s : Tcp M B E R O} (created : Tcp.new mem config arenas key = ok (some s)) :
    RowsEcho mem s := by
  unfold Tcp.new at created
  obtain ⟨_, _, created⟩ := TcpLayerScoreboard.bind_ok_inv created
  split at created
  · cases Result.ok_injective created
  · obtain ⟨_, _, created⟩ := TcpLayerScoreboard.bind_ok_inv created
    obtain ⟨_, count, created⟩ := TcpLayerScoreboard.bind_ok_inv created
    split at created
    · cases Result.ok_injective created
    · obtain ⟨_, _, created⟩ := TcpLayerScoreboard.bind_ok_inv created
      dsimp only at created
      split at created
      · cases Result.ok_injective created
      · obtain ⟨_, _, created⟩ := TcpLayerScoreboard.bind_ok_inv created
        split at created
        · obtain ⟨_, reset, created⟩ := TcpLayerScoreboard.bind_ok_inv created
          obtain rfl := (Option.some.inj (Result.ok_injective created)).symm
          obtain ⟨count', allReset⟩ := TcpLayerTopStart.reset_rows_spec rowLaw count reset
          intro i row slot
          obtain ⟨_, slots, hidx, lookup⟩ := slot
          have same := Result.ok_injective (slots.symm.trans count')
          obtain ⟨_, _, resetRow⟩ := allReset i (same ▸ hidx) row lookup
          exact reset_closed_echo_row _ _ _ _ resetRow
        · cases Result.ok_injective created

/-- LISTEN preserves the host echo facts on every successful native run,
including requests that return a call error. -/
theorem tcp_listen_echo {M B E R O : Type} {mem : memory.Memory M B E R O}
    (rowLaw : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    {s next : Tcp M B E R O} {i n : Usize} {port : U16} {bound : conn.Bound}
    {reply : core.result.Result Name user.CallError}
    (run : Tcp.listen mem s i port bound = ok (reply, next))
    (count : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok n)
    (echo : RowsEcho mem s) : RowsEcho mem next := by
  unfold Tcp.listen at run
  obtain ⟨_, _, run⟩ := TcpLayerScoreboard.bind_ok_inv run
  dsimp only at run
  split at run
  · rw [← (Prod.mk.inj (Result.ok_injective run)).2]
    exact echo
  · obtain ⟨_, _, run⟩ := TcpLayerScoreboard.bind_ok_inv run
    split at run
    · rw [← (Prod.mk.inj (Result.ok_injective run)).2]
      exact echo
    · obtain ⟨⟨selected, back⟩, pick, run⟩ := TcpLayerScoreboard.bind_ok_inv run
      simp only [uncurry_apply_pair] at run
      cases selected with
      | none =>
        rw [← (Prod.mk.inj (Result.ok_injective run)).2]
        exact echo.frame (rowLaw.2.2.2 s.rows i back pick)
      | some _ =>
        obtain ⟨⟨status, _⟩, opened, run⟩ := TcpLayerScoreboard.bind_ok_inv run
        simp only [uncurry_apply_pair] at run
        have after := open_passive_echo _ _ _ _ opened (echo.picked rowLaw count pick)
        cases status <;>
          rw [← (Prod.mk.inj (Result.ok_injective run)).2] <;>
          exact echo.store rowLaw pick rfl after

theorem tcp_host_close_echo {M B E R O : Type} {mem : memory.Memory M B E R O}
    (rowLaw : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    {s next : Tcp M B E R O} {n : Usize} {now : U64} {nm : fictionet_interface_streams.tcp.TcpName}
    {reply : fictionet_interface_streams.tcp.TcpHostAnswer}
    (run : Tcp.host_close mem s now nm = ok (reply, next))
    (count : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok n)
    (echo : RowsEcho mem s) : RowsEcho mem next := by
  obtain ⟨_, _, _, actual, selected, read, absent, stale, valid⟩ :=
    TcpLayerTopCloseSpec.host_close_spec mem rowLaw s now nm
  rw [(Prod.mk.inj (Result.ok_injective (run.symm.trans actual))).2]
  cases selected with
  | none => exact echo.frame (absent rfl).2.1
  | some row =>
    have old := echo.at_read rowLaw count read
    by_cases generation : row.generation = nm.generation
    · obtain ⟨_, _, close, store, _⟩ := valid row rfl generation
      exact echo.of_row_set store (user_close_echo _ _ _ _ close old)
    · exact echo.of_row_set (stale row rfl generation).2.2 old

theorem tcp_host_abort_echo {M B E R O : Type} {mem : memory.Memory M B E R O}
    (rowLaw : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    {s next : Tcp M B E R O} {n : Usize} {now : U64} {nm : fictionet_interface_streams.tcp.TcpName}
    {reply : fictionet_interface_streams.tcp.TcpHostAnswer}
    (run : Tcp.host_abort mem s now nm = ok (reply, next))
    (count : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok n)
    (echo : RowsEcho mem s) : RowsEcho mem next := by
  obtain ⟨_, _, _, actual, selected, read, absent, stale, valid⟩ :=
    TcpLayerTopCloseSpec.host_abort_spec mem rowLaw s now nm
  rw [(Prod.mk.inj (Result.ok_injective (run.symm.trans actual))).2]
  cases selected with
  | none => exact echo.frame (absent rfl).2.1
  | some row =>
    have old := echo.at_read rowLaw count read
    by_cases generation : row.generation = nm.generation
    · obtain ⟨expired, kept⟩ := valid row rfl generation
      cases due : isTimeWaitDue row now
      · obtain ⟨_, _, abort, store, _⟩ := kept due
        exact echo.of_row_set store (user_abort_echo _ _ _ _ abort old)
      · exact echo.of_row_set (expired due).2.1 ⟨old.1, reopen_none_echo reopenState_NONE_eq⟩
    · exact echo.of_row_set (stale row rfl generation).2.2 old

section host
variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- `Tcp.row_would_owe_reset` on a Phase 3 or Phase 2 row (`IsClosingState` or
`IsOpenDataState`): always `ok false` in 2H (since `tick_row_for_take` runs
before `row_would_owe_reset`). -/
theorem row_would_owe_reset_phase3_spec (s : Tcp M Bf Rn Rw Ow) (at_ : Usize)
    (row : conn.Conn Bf Rn) (seg : arrive.Seg)
    (hrow : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows at_ = ok (some row))
    (hst : IsClosingState row.state ∨ IsOpenDataState row.state) :
    Tcp.row_would_owe_reset mem s at_ seg = ok false := by
  unfold Tcp.row_would_owe_reset
  rw [hrow, bind_ok]
  dsimp only
  rw [arrive_has_spec, bind_ok]
  cases ((seg.flags &&& arrive.RST) != 0#u8)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rcases hst with h | h <;> cases hs : row.state <;> simp [IsClosingState, IsOpenDataState, hs] at h ⊢
  · rfl

end host

#print axioms TcpLayerTopCloseArriveSpec.reopen_from_time_wait_frame_spec
#print axioms TcpLayerTopCloseArriveSpec.reopen_from_time_wait_spec
#print axioms TcpLayerTopCloseArriveSpec.reopen_saved_path_room

end TcpLayerTopCloseArriveSpec
