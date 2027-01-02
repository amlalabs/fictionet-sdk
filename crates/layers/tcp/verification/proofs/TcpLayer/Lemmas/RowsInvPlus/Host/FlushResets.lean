import TcpLayer.Lemmas.Handshake.Specs.MatchesPeerSpec
import TcpLayer.Lemmas.RowsInvPlus.Host.FlushReset
import TcpLayer.Lemmas.RowsInvPlus.Host.Steps
import TcpLayer.Lemmas.RowsInvPlus.WithMarks
import TcpLayer.Lemmas.Tier1.RingAfterFlush
import TcpLayer.Lemmas.Tier1.RowsAfterFlush
import TcpLayer.Effect.Tcp.SameEnds

/-! # The resets that leave before the SYN of an active OPEN go to the queue

`Tcp::resets_first` counts them, and with room for that many `Tcp::flush_resets_first` puts each into the host's queue
and its `flushAbort` into the log. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus TcpLayerTier1

set_option autoImplicit false

namespace TcpLayerTopRowsInvPlusHost

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {at_ : Usize} {ends : conn.Ends} {t : Nat}

theorem reset_first_spec (laws : TcpStorageLaws mem) (rows : Rw) (i at_ : Usize) (ends : conn.Ends) :
    ∃ b, Tcp.reset_first mem rows i at_ ends = ok b ∧ (b = true ↔ ∃ c e sq tos hop tsP tsV tsE,
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows i = ok (some c) ∧
        c.reset = .Owed e sq tos hop tsP tsV tsE ∧ (i = at_ ∨ e = ends)) := by
  obtain ⟨o, _, read, -⟩ := laws.rows.1 rows i
  unfold Tcp.reset_first
  rw [read, bind_ok]
  cases o with
  | none => exact ⟨false, rfl, by simp⟩
  | some c =>
  dsimp only
  cases owes : c.reset with
  | None =>
    refine ⟨false, rfl, ⟨nofun, ?_⟩⟩
    rintro ⟨d, _, _, _, _, _, _, _, same, is, -⟩
    obtain rfl := Option.some.inj (Library.ok_inj same)
    rw [owes] at is; cases is
  | Owed e =>
    dsimp only
    obtain ⟨b, run, is⟩ := TcpEffect.same_ends_spec e ends
    by_cases own : i = at_
    · rw [ite_eq_left own]
      exact ⟨true, rfl, fun _ => ⟨c, e, _, _, _, _, _, _, rfl, owes, .inl own⟩, fun _ => rfl⟩
    · rw [ite_eq_right own]
      refine ⟨b, run, is.trans ⟨fun same => ⟨c, e, _, _, _, _, _, _, rfl, owes, .inr same⟩, ?_⟩⟩
      rintro ⟨d, _, _, _, _, _, _, _, same, is, here⟩
      obtain rfl := Option.some.inj (Library.ok_inj same)
      rw [owes] at is
      cases is
      exact here.resolve_left own

/-- No row owes a reset that goes before the SYN of `ends` from the place `at_`. -/
def ResetsGone (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (at_ : Usize) (ends : conn.Ends) : Prop :=
  ∀ i, Tcp.reset_first mem s.rows i at_ ends = ok false

theorem ResetsGone.own {s : Tcp M Bf Rn Rw Ow} (gone : ResetsGone mem s at_ ends) (laws : TcpStorageLaws mem) :
    OwesNone mem s at_ := fun c read => by
  obtain ⟨_, run, is⟩ := reset_first_spec laws s.rows at_ at_ ends
  cases Library.ok_inj (run.symm.trans (gone at_))
  cases owes : c.reset with
  | None => rfl
  | Owed => exact nomatch is.mpr ⟨c, _, _, _, _, _, _, _, read, owes, .inl rfl⟩

theorem ResetsGone.pair {s : Tcp M Bf Rn Rw Ow} (gone : ResetsGone mem s at_ ends) (laws : TcpStorageLaws mem) {i : Usize}
    {row : conn.Conn Bf Rn} (slot : SlotSome mem s i row) : TcpEffect.resetEnds row.reset ≠ some ends := fun named => by
  obtain ⟨_, _, _, read⟩ := slot
  obtain ⟨_, run, is⟩ := reset_first_spec laws s.rows i at_ ends
  cases Library.ok_inj (run.symm.trans (gone i))
  cases owes : row.reset with
  | None => rw [owes] at named; cases named
  | Owed => rw [owes] at named; exact nomatch is.mpr ⟨row, _, _, _, _, _, _, _, read, owes, .inr (Option.some.inj named)⟩

private theorem not_first_of_none (laws : TcpStorageLaws mem) {s : Tcp M Bf Rn Rw Ow} {i : Usize} (none_ : OwesNone mem s i) :
    Tcp.reset_first mem s.rows i at_ ends = ok false := by
  obtain ⟨b, run, is⟩ := reset_first_spec laws s.rows i at_ ends
  cases b with
  | false => exact run
  | true =>
    obtain ⟨c, _, _, _, _, _, _, _, read, owes, -⟩ := is.mp rfl
    rw [none_ c read] at owes; cases owes

private theorem not_first_taken (laws : TcpStorageLaws mem) {a b : Tcp M Bf Rn Rw Ow} {i : Usize} (step : ResetsTaken mem a b)
    (before : Tcp.reset_first mem a.rows i at_ ends = ok false) : Tcp.reset_first mem b.rows i at_ ends = ok false := by
  rcases step.row i with same | ⟨_, -, after⟩
  · rw [← before]; simp only [Tcp.reset_first, same]
  · exact not_first_of_none laws fun c read => by cases Library.ok_inj (after.symm.trans read); rfl

private theorem gone_of_loop (laws : TcpStorageLaws mem) {count : Usize} (left : Nat) {s s' : Tcp M Bf Rn Rw Ow} {i : Usize}
    (rest : count.val - i.val = left) (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (run : Tcp.flush_resets_first_loop mem s at_ ends count i = ok s') : ResetsTaken mem s s' ∧
      ∀ j : Usize, i.val ≤ j.val → Tcp.reset_first mem s'.rows j at_ ends = ok false := by
  induction left generalizing s i with
  | zero =>
    have past : ¬ i < count := fun below => by have : i.val < count.val := below; omega
    rw [Tcp.flush_resets_first_loop, ite_eq_right past] at run
    obtain rfl := Library.ok_inj run
    exact ⟨⟨rfl, rfl, fun _ => .inl rfl⟩, fun j after => not_first_of_none laws fun c read => by
      cases Library.ok_inj ((laws.rows.2.2.1 s.rows count j counted (by omega)).symm.trans read)⟩
  | succ left ih =>
    have below : i.val < count.val := by omega
    obtain ⟨b, first, -⟩ := reset_first_spec laws s.rows i at_ ends
    obtain ⟨next, one, nextVal⟩ := Library.usize_add_ok i 1#usize (by simp; scalar_tac)
    replace nextVal : next.val = i.val + 1 := by simpa using nextVal
    rw [Tcp.flush_resets_first_loop, ite_eq_left (show i < count from below), first, bind_ok] at run
    obtain ⟨mid, moved, run⟩ := Library.bind_ok_inv run
    rw [one, bind_ok] at run
    have step : ResetsTaken mem s mid ∧ Tcp.reset_first mem mid.rows i at_ ends = ok false := by
      cases b with
      | false => cases Library.ok_inj moved; exact ⟨⟨rfl, rfl, fun _ => .inl rfl⟩, first⟩
      | true => exact (resetsTaken_of_flush laws moved).imp_right (not_first_of_none laws)
    obtain ⟨taken, gone⟩ := ih (by omega) (step.1.count.trans counted) run
    refine ⟨step.1.trans taken, fun j after => ?_⟩
    by_cases here : i = j
    · exact here ▸ not_first_taken laws taken step.2
    · exact gone j (by have : i.val ≠ j.val := fun e => here (UScalar.eq_of_val_eq e); omega)

/-- After `Tcp::flush_resets_first` no row owes one of those resets. -/
theorem ResetsGone.of_flush (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow} {opens : Bool}
    (run : Tcp.flush_resets_first mem s at_ ends opens = ok s') : ResetsGone mem s' at_ ends := by
  obtain ⟨count, counted, run⟩ := Library.bind_ok_inv run
  obtain ⟨mid, loop, run⟩ := Library.bind_ok_inv run
  have gone : ResetsGone mem mid at_ ends := fun j => (gone_of_loop laws count.val (by simp) counted loop).2 j (by simp)
  cases opens with
  | false => exact Library.ok_inj run ▸ gone
  | true => obtain ⟨_, rfl⟩ := TcpEffect.owed_go_first_frame run; exact gone

/-- The resets of the `left` places from `i` on that leave before the SYN. -/
private def resetsFirstFrom (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (at_ : Usize)
    (ends : conn.Ends) (t left i : Nat) : List (CallsEv Msg) :=
  (List.range' i left).flatMap fun i => resetFirstSteps mem s at_ ends t ⟨BitVec.ofNat _ i⟩

private theorem resetsFirstFrom_succ (s : Tcp M Bf Rn Rw Ow) (left i : Nat) :
    resetsFirstFrom mem s at_ ends t (left + 1) i =
      resetFirstSteps mem s at_ ends t ⟨BitVec.ofNat _ i⟩ ++ resetsFirstFrom mem s at_ ends t left (i + 1) := by
  rw [resetsFirstFrom, List.range'_succ, List.flatMap_cons]; rfl

theorem usize_ofNat_val (i : Usize) : (⟨BitVec.ofNat _ i.val⟩ : Usize) = i :=
  congrArg UScalar.mk ((BitVec.ofNat_toNat _ i.bv).trans (BitVec.setWidth_eq _))

/-- The place `i` counts once if its reset goes first. -/
theorem resetFirstSteps_eq {s : Tcp M Bf Rn Rw Ow} {i : Usize} {b : Bool}
    (first : Tcp.reset_first mem s.rows i at_ ends = ok b) :
    resetFirstSteps mem s at_ ends t ⟨BitVec.ofNat _ i.val⟩ = if b then resetSteps mem s i t else [] := by
  rw [usize_ofNat_val]
  simp only [resetFirstSteps, first, Result.match.ok]
  cases b <;> rfl

/-- A place whose reset goes first owes one. -/
theorem reset_first_owes (laws : TcpStorageLaws mem) {s : Tcp M Bf Rn Rw Ow} {i : Usize}
    (first : Tcp.reset_first mem s.rows i at_ ends = ok true) : ∃ c e sq tos hop tsP tsV tsE,
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some c) ∧
        c.reset = .Owed e sq tos hop tsP tsV tsE ∧ resetSteps mem s i t = [.flushAbort t (slotRecordId i c)] := by
  obtain ⟨_, run, is⟩ := reset_first_spec laws s.rows i at_ ends
  cases Library.ok_inj (run.symm.trans first)
  obtain ⟨c, e, sq, tos, hop, tsP, tsV, tsE, read, owes, -⟩ := is.mp rfl
  exact ⟨c, e, sq, tos, hop, tsP, tsV, tsE, read, owes, by simp only [resetSteps, rowAt_of_read read, owes]⟩

private theorem resets_first_loop_spec (laws : TcpStorageLaws mem) (s : Tcp M Bf Rn Rw Ow) {count : Usize} (t : Nat)
    (left : Nat) (resets i : Usize) (rest : count.val - i.val = left) (small : resets.val ≤ i.val) :
    ∃ n, Tcp.resets_first_loop mem s.rows at_ ends count resets i = ok n ∧
      n.val = resets.val + (resetsFirstFrom mem s at_ ends t left i.val).length := by
  induction left generalizing resets i with
  | zero =>
    rw [Tcp.resets_first_loop, ite_eq_right (show ¬ i < count from fun below => by have : i.val < count.val := below; omega)]
    exact ⟨resets, rfl, rfl⟩
  | succ left ih =>
    have below : i.val < count.val := by omega
    have top := count.hBounds
    obtain ⟨b, first, -⟩ := reset_first_spec laws s.rows i at_ ends
    obtain ⟨next, one, nextVal⟩ := Library.usize_add_ok i 1#usize (by simp; scalar_tac)
    replace nextVal : next.val = i.val + 1 := by simpa using nextVal
    rw [Tcp.resets_first_loop, ite_eq_left (show i < count from below), first, bind_ok]
    simp only [resetsFirstFrom_succ, resetFirstSteps_eq first, List.length_append]
    cases b with
    | false =>
      obtain ⟨n, run, is⟩ := ih resets next (by omega) (by omega)
      rw [nextVal] at is
      exact ⟨n, by simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, one, run], by simpa using is⟩
    | true =>
      obtain ⟨more, grown, moreVal⟩ := Library.usize_add_ok resets 1#usize (by simp; scalar_tac)
      replace moreVal : more.val = resets.val + 1 := by simpa using moreVal
      obtain ⟨_, _, _, _, _, _, _, _, -, -, steps⟩ := reset_first_owes (t := t) laws first
      obtain ⟨n, run, is⟩ := ih more next (by omega) (by omega)
      rw [nextVal] at is
      exact ⟨n, by simp only [↓reduceIte, grown, bind_ok, one, run], by simp [steps]; omega⟩

/-- `Tcp::resets_first` answers how many resets the OPEN puts in the queue. -/
theorem resets_first_spec (laws : TcpStorageLaws mem) (s : Tcp M Bf Rn Rw Ow) {count : Usize}
    (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (at_ : Usize) (ends : conn.Ends) (t : Nat) :
    ∃ n, Tcp.resets_first mem s at_ ends = ok n ∧ n.val = (resetsFirstSteps mem s at_ ends t).length := by
  unfold Tcp.resets_first resetsFirstSteps
  simp only [counted, bind_ok, Result.match.ok]
  simpa [resetsFirstFrom, List.range_eq_range'] using
    resets_first_loop_spec (at_ := at_) (ends := ends) laws s (count := count) t count.val 0#usize 0#usize
    (by simp) (by simp)

/-- The reset that the row of the OPEN owes is one of them. -/
theorem resets_first_pos (laws : TcpStorageLaws mem) {s : Tcp M Bf Rn Rw Ow} {count : Usize} {row : conn.Conn Bf Rn}
    (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (inside : at_.val < count.val)
    (read : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row))
    (owes : row.reset ≠ .None) (ends : conn.Ends) :
    ∃ n, Tcp.resets_first mem s at_ ends = ok n ∧ 0 < n.val := by
  obtain ⟨n, run, many⟩ := resets_first_spec laws s counted at_ ends 0
  refine ⟨n, run, many ▸ List.length_pos_of_mem (a := .flushAbort 0 (slotRecordId at_ row)) ?_⟩
  obtain ⟨b, first, is⟩ := reset_first_spec laws s.rows at_ at_ ends
  cases reset : row.reset with
  | None => exact absurd reset owes
  | Owed =>
    obtain rfl := is.mpr ⟨row, _, _, _, _, _, _, _, read, reset, .inl rfl⟩
    simp only [resetsFirstSteps, counted, Result.match.ok, List.mem_flatMap, List.mem_range]
    refine ⟨at_.val, inside, ?_⟩
    rw [resetFirstSteps_eq first]
    simp only [↓reduceIte, resetSteps, rowAt_of_read read, reset, List.mem_singleton]

private theorem flush_loop_returns (laws : TcpStorageLaws mem) {s₀ : Tcp M Bf Rn Rw Ow} {count : Usize} (left : Nat)
    {s : Tcp M Bf Rn Rw Ow} {i : Usize} (rest : count.val - i.val = left)
    (startLt : s.owed_start.val < ((owedLaw laws).view s.owed).length)
    (capOk : ((owedLaw laws).view s.owed).length ≤ Usize.max / 2)
    (same : ∀ j : Usize, i.val ≤ j.val → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s₀.rows j)
    (room : s.owed_len.val + (resetsFirstFrom mem s₀ at_ ends t left i.val).length ≤
      ((owedLaw laws).view s.owed).length) :
    ∃ s', Tcp.flush_resets_first_loop mem s at_ ends count i = ok s' ∧
      s'.owed_start.val < ((owedLaw laws).view s'.owed).length ∧ s'.owed_len.val ≤ ((owedLaw laws).view s'.owed).length := by
  induction left generalizing s i with
  | zero =>
    rw [Tcp.flush_resets_first_loop, ite_eq_right (show ¬ i < count from fun below => by have : i.val < count.val := below; omega)]
    exact ⟨s, rfl, startLt, by simpa [resetsFirstFrom] using room⟩
  | succ left ih =>
    have below : i.val < count.val := by omega
    obtain ⟨b, first, -⟩ := reset_first_spec laws s₀.rows i at_ ends
    obtain ⟨next, one, nextVal⟩ := Library.usize_add_ok i 1#usize (by simp; scalar_tac)
    replace nextVal : next.val = i.val + 1 := by simpa using nextVal
    rw [Tcp.flush_resets_first_loop, ite_eq_left (show i < count from below)]
    simp only [show Tcp.reset_first mem s.rows i at_ ends = ok b by
      rw [← first]; simp only [Tcp.reset_first, same i (Nat.le_refl _)], bind_ok]
    simp only [resetsFirstFrom_succ, resetFirstSteps_eq first, List.length_append] at room
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, one]
      exact ih (by omega) startLt capOk (fun j after => same j (by omega)) (by rw [nextVal]; omega)
    | true =>
      obtain ⟨_, _, _, _, _, _, _, _, -, -, steps⟩ := reset_first_owes (t := t) laws first
      simp only [↓reduceIte, steps, List.length_singleton] at room ⊢
      obtain ⟨mid, run⟩ := flush_row_reset_returns laws startLt capOk (by omega) i
      have grown := ringGrown_of_flush laws startLt capOk run
      have := grown.length
      simp only [run, bind_ok, one]
      exact ih (by omega) (by rw [grown.start, grown.places]; exact startLt) (grown.places ▸ capOk)
        (fun j after => (row_of_flush laws run fun e => by rw [e] at after; omega).trans (same j (by omega)))
        (by rw [nextVal, grown.places]; omega)

/-- With room for all of them they go to the queue. -/
theorem flush_resets_first_returns (laws : TcpStorageLaws mem) {s : Tcp M Bf Rn Rw Ow} {count n : Usize}
    (startLt : s.owed_start.val < ((owedLaw laws).view s.owed).length)
    (capOk : ((owedLaw laws).view s.owed).length ≤ Usize.max / 2)
    (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (resets : Tcp.resets_first mem s at_ ends = ok n)
    (room : s.owed_len.val + n.val ≤ ((owedLaw laws).view s.owed).length) (opens : Bool) :
    ∃ s', Tcp.flush_resets_first mem s at_ ends opens = ok s' := by
  obtain ⟨_, run, many⟩ := resets_first_spec laws s counted at_ ends 0
  cases Library.ok_inj (run.symm.trans resets)
  obtain ⟨mid, loop, inside, fits⟩ := flush_loop_returns (at_ := at_) (ends := ends) (count := count)
      (i := 0#usize) laws (s₀ := s) (t := 0)
    count.val (by simp) startLt capOk (fun _ _ => rfl) (by
      simpa [many, resetsFirstSteps, resetsFirstFrom, counted, Result.match.ok, List.range_eq_range'] using room)
  simp only [Tcp.flush_resets_first, counted, loop, bind_ok]
  cases opens with
  | false => exact ⟨mid, rfl⟩
  | true => exact TcpEffect.owed_go_first_total inside fits

section Flush

variable {s₀ : Tcp M Bf Rn Rw Ow} {now eff : U64} {count : Usize} {h : List LayerEv}

private theorem flush_loop_plus (left : Nat) {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {i : Usize}
    (rest : count.val - i.val = left)
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (heff : eff.val = max s.clock.val (callTime now))
    (clock : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now = t)
    (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (same : ∀ j : Usize, i.val ≤ j.val → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s₀.rows j)
    (room : s.owed_len.val + (resetsFirstFrom mem s₀ at_ ends t left i.val).length ≤
      ((owedLaw laws).view s.owed).length) :
    ∃ s', Tcp.flush_resets_first_loop mem { s with clock := eff } at_ ends count i = ok { s' with clock := eff } ∧
      eff.val = max s'.clock.val (callTime now) ∧ ResetsTaken mem s s' ∧
      TcpTopInvPlus mem laws config key cookieKey deviceMtu s' (l ++ resetsFirstFrom mem s₀ at_ ends t left i.val) h ∧
      OnTime (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)) l
        (resetsFirstFrom mem s₀ at_ ends t left i.val) t t ∧
      (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock
        (l ++ resetsFirstFrom mem s₀ at_ ends t left i.val) now = t := by
  induction left generalizing s l i with
  | zero =>
    rw [Tcp.flush_resets_first_loop, ite_eq_right (show ¬ i < count from fun below => by have : i.val < count.val := below; omega)]
    exact ⟨s, rfl, heff, ⟨rfl, rfl, fun _ => .inl rfl⟩,
      by simpa [resetsFirstFrom] using H,
      fun fine => by simpa [resetsFirstFrom] using fine, by simpa [resetsFirstFrom] using clock⟩
  | succ left ih =>
    have below : i.val < count.val := by omega
    obtain ⟨b, first, is⟩ := reset_first_spec laws s.rows i at_ ends
    have first₀ : Tcp.reset_first mem s₀.rows i at_ ends = ok b := by
      rw [← first]; simp only [Tcp.reset_first, same i (Nat.le_refl _)]
    obtain ⟨next, one, nextVal⟩ := Library.usize_add_ok i 1#usize (by simp; scalar_tac)
    replace nextVal : next.val = i.val + 1 := by simpa using nextVal
    rw [Tcp.flush_resets_first_loop, ite_eq_left (show i < count from below)]
    simp only [first, bind_ok]
    simp only [resetsFirstFrom_succ, resetFirstSteps_eq first₀] at room ⊢
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, bind_ok, one] at room ⊢
      obtain ⟨s', run, late, taken, H', fine, last⟩ := ih (i := next) (by omega) H heff clock counted
        (fun j after => same j (by omega)) (by rw [nextVal]; exact room)
      rw [nextVal] at H' fine last
      exact ⟨s', run, late, taken, H', fine, last⟩
    | true =>
      obtain ⟨c, e, sq, tos, hop, tsP, tsV, tsE, read, owes, steps⟩ := reset_first_owes (t := t) laws first₀
      rw [← same i (Nat.le_refl _)] at read
      simp only [↓reduceIte, steps, List.length_append, List.length_singleton, one, bind_ok] at room ⊢
      obtain ⟨_, _, rows, -⟩ := H.witness
      have closed : c.state = .Closed := by
        by_contra live
        have none_ := (rows.1.rows i c ⟨count, counted, below, read⟩).live_no_reset live
        rw [owes] at none_; cases none_
      obtain ⟨mid, run, midClock, midCount, midRow, -, H', fine⟩ :=
        step_flush_row_reset_owed_plus now eff i c e sq tos hop tsP tsV tsE H heff ⟨count, counted, below, read⟩ closed
          owes (by omega)
      rw [clock] at H' fine
      have step := resetsTaken_of_flush laws run
      have grown := ringGrown_of_flush laws (s := { s with clock := eff })
        H.clock_inv.owed_start_lt H.clock_inv.owed_cap_ok run
      have clock' : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock
          (l ++ [.flushAbort t (slotRecordId i c)]) now = t := by
        change max (callTime now) (Rfc.latest _ _) = t
        rw [TcpLayerTopHandshakeStatusSet.latest_append_eq_clock l (.flushAbort t (slotRecordId i c)) now
          (by rw [← clock]; rfl), clock]
        exact Nat.max_eq_right (clock ▸ Nat.le_max_left _ _)
      obtain ⟨s', run', late, taken, H'', fine', last⟩ := ih (i := next) (by omega) H'
        (by rw [midClock, heff]; omega) clock' (midCount.trans counted)
        (fun j after => by
          rw [midRow j, ite_eq_right (fun e => by have := congrArg UScalar.val e; omega)]; exact same j (by omega))
        (by have := grown.length; have := grown.places; rw [nextVal]; dsimp only at *; omega)
      rw [nextVal] at H'' fine' last
      rw [show ({ mid with clock := eff } : Tcp M Bf Rn Rw Ow) = mid by rw [← midClock]] at run'
      exact ⟨s', by rw [run, bind_ok]; exact run', late,
        ResetsTaken.trans ⟨step.1.count, step.1.generation, step.1.row⟩ taken,
        by simpa using H'', fun known => by simpa using fine' (fine known),
        by simpa using last⟩

/-- With room for all of them, the resets that leave before the SYN go to the host's queue. No row owes
one of them then. -/
theorem step_flush_resets_first_plus {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    (H : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (heff : eff.val = max s.clock.val (callTime now)) (at_ : Usize) (ends : conn.Ends) (opens : Bool) :
    let r := tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)
    let steps := resetsFirstSteps mem s at_ ends (r.clock l now)
    s.owed_len.val + steps.length ≤ ((owedLaw laws).view s.owed).length →
    ∃ s', Tcp.flush_resets_first mem { s with clock := eff } at_ ends opens = ok { s' with clock := eff } ∧
      eff.val = max s'.clock.val (callTime now) ∧ ResetsTaken mem s s' ∧ ResetsGone mem s' at_ ends ∧
      TcpTopInvPlus mem laws config key cookieKey deviceMtu s' (l ++ steps) h ∧
      OnTime r l steps (r.clock l now) (r.clock l now) ∧ r.clock (l ++ steps) now = r.clock l now := by
  intro r steps room
  obtain ⟨_, _, rows, -⟩ := H.witness
  obtain ⟨count, counted, -⟩ := rows.1.count_ok
  have named : steps = resetsFirstFrom mem s at_ ends (r.clock l now) count.val 0 := by
    simp only [steps, resetsFirstSteps, resetsFirstFrom, counted, Result.match.ok, List.range_eq_range']
  rw [named] at room ⊢
  obtain ⟨mid, loop, late, taken, H', fine, last⟩ :=
    flush_loop_plus (i := 0#usize) count.val (by simp) H heff rfl counted
    (fun _ _ => rfl) (by simpa using room)
  obtain ⟨owed, run, same⟩ : ∃ owed, Tcp.flush_resets_first mem { s with clock := eff } at_ ends opens =
      ok { mid with owed, clock := eff } ∧ TcpEffect.SameButMarks ((owedLaw laws).view owed) ((owedLaw laws).view mid.owed) := by
    simp only [Tcp.flush_resets_first, counted, bind_ok, loop]
    cases opens with
    | false => exact ⟨mid.owed, rfl, rfl⟩
    | true =>
      obtain ⟨_, marked⟩ := TcpEffect.owed_go_first_total (mem := mem) (s := { mid with clock := eff }) (ends := ends)
        (lw := owedLaw laws) H'.clock_inv.owed_start_lt H'.clock_inv.owed_len_le
      obtain ⟨owed, rfl, ⟨same, -⟩⟩ := TcpEffect.owed_go_first_marks (owedLaw laws) marked
      exact ⟨owed, marked, same⟩
  exact ⟨{ mid with owed }, run, late, { taken with }, .of_flush (s' := { mid with owed, clock := eff }) laws run,
    by simpa using H'.with_marks same, by simpa using fine, by simpa using last⟩

end Flush

end TcpLayerTopRowsInvPlusHost
