import TcpLayer.Lemmas.Congestion
import TcpLayer.Lemmas.Handshake.Arrive.Dispatch
import TcpLayer.Lemmas.Handshake.Icmp.Trace
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Timers.Rto.Specs
import CodecMeaning
import TcpProtoSpec.Progress
import TcpLayer.Lemmas.Handshake.Icmp.Specs.Quoted
/-! # TcpLayerTopHandshakeIcmpSpecs: seqInFlight from lift_seq, the hard close and abort_syn_sent_spec -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeRowSpecs
open TcpLayerTopHandshakeConnSpecs
open TcpLayerTopHandshakeHostSpecs
open TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeHostLog
open TcpLayerTopHandshakeSynSentSpecs
open TcpLayerTopHandshakeArriveDispatch
open TcpLayerTopHandshakeIcmpTrace
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeIcmpSpecs

theorem seqInFlight_of_lift_seq {M : Type} {a : Agreed} {p : List Event}
    {ie : IcmpError M} {una max pos : U64} {q : U32}
    (hiss : (sndState a p).iss.isSome = true)
    (huna : (sndState a p).una = UInt32.ofNat una.val)
    (hnxt : (sndState a p).nxt = UInt32.ofNat max.val)
    (hq : ie.quotedSeq = some (UInt32.ofNat q.val))
    (huna_ge : 4294967296 ≤ una.val)
    (huna_lt : una.val < 2 ^ 62)
    (hdiff : max.val - una.val ≤ 1073741826)
    (hlift : seq.lift_seq una q = ok pos)
    (hle : una.val ≤ pos.val) (hlt : pos.val < max.val) :
    ie.seqInFlight a p = true := by
  unfold IcmpError.seqInFlight
  dsimp only
  rw [hiss, ite_eq_left rfl, hq, huna, hnxt]
  have hpos_eq : pos.val = TcpLayerAcceptable.lifted una.val q.val := by
    obtain ⟨p', hp', hpv⟩ := ok_of_spec (lift_seq_spec una q huna_lt)
    rw [hlift] at hp'; obtain rfl := TcpLayerScoreboard.ok_inj hp'; exact hpv
  have hmod : pos.val % 4294967296 = q.val := by
    have hq_lt : q.val < 4294967296 := by scalar_tac
    have hlo : una.val % 4294967296 < 4294967296 := Nat.mod_lt _ (by norm_num)
    have hpos_le := hle
    rw [hpos_eq] at hpos_le ⊢
    unfold TcpLayerAcceptable.lifted at hpos_le ⊢
    set d := TcpLayerAcceptable.dist una.val q.val with hd_def
    have hd_lt : d < 4294967296 := by
      rw [hd_def]; unfold TcpLayerAcceptable.dist; exact Nat.mod_lt _ (by norm_num)
    have hadd_mod : (una.val + d) % 4294967296 = q.val := by
      rw [hd_def]; unfold TcpLayerAcceptable.dist
      rw [Nat.add_mod, Nat.mod_mod, Nat.add_mod_mod,
          show una.val % 4294967296 + (q.val + 4294967296 - una.val % 4294967296) =
            q.val + 4294967296 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hq_lt]
    by_cases hhalf : d < 2147483648
    · rw [ite_eq_left hhalf]; exact hadd_mod
    · rw [ite_eq_right hhalf] at hpos_le
      omega
  have hq_eq : UInt32.ofNat q.val = UInt32.ofNat pos.val := by
    apply UInt32.toNat_inj.mp
    change q.val % 4294967296 = pos.val % 4294967296
    have hq_lt : q.val < 4294967296 := by scalar_tac
    rw [hmod, Nat.mod_eq_of_lt hq_lt]
  have hlt32_of_gap : ∀ (x y : Nat), x < y → y - x < 2 ^ 31 →
      TcpProtoSpec.lt32 (UInt32.ofNat x) (UInt32.ofNat y) = true := by
    intro x y hxy hgap
    unfold TcpProtoSpec.lt32 SerialArithmetic.classify
    have hx_v : SerialArithmetic.Valid SerialArithmetic.tcpBits (UInt32.ofNat x).toNat :=
      ⟨by decide, (UInt32.ofNat x).toNat_lt⟩
    have hy_v : SerialArithmetic.Valid SerialArithmetic.tcpBits (UInt32.ofNat y).toNat :=
      ⟨by decide, (UInt32.ofNat y).toNat_lt⟩
    rw [ite_eq_left ⟨hx_v, hy_v⟩]
    have hxm : (UInt32.ofNat x).toNat = x % 4294967296 := rfl
    have hym : (UInt32.ofNat y).toNat = y % 4294967296 := rfl
    have hne : (UInt32.ofNat x).toNat ≠ (UInt32.ofNat y).toNat := by omega
    rw [ite_eq_right hne]
    have hcond : ((UInt32.ofNat x).toNat < (UInt32.ofNat y).toNat ∧
        (UInt32.ofNat y).toNat - (UInt32.ofNat x).toNat < SerialArithmetic.half SerialArithmetic.tcpBits) ∨
        ((UInt32.ofNat y).toNat < (UInt32.ofNat x).toNat ∧
        SerialArithmetic.half SerialArithmetic.tcpBits < (UInt32.ofNat x).toNat - (UInt32.ofNat y).toNat) := by
      simp only [SerialArithmetic.half, SerialArithmetic.modulus, SerialArithmetic.tcpBits, hxm, hym]; omega
    rw [ite_eq_left hcond]
    decide
  rw [hq_eq]
  simp only [Bool.and_eq_true]
  constructor
  · unfold TcpProtoSpec.le32
    simp only [Bool.or_eq_true, beq_iff_eq]
    by_cases heq : una.val = pos.val
    · exact Or.inl (by rw [heq])
    · exact Or.inr (hlt32_of_gap una.val pos.val (by omega) (by omega))
  · exact hlt32_of_gap pos.val max.val hlt (by omega)

/-- A quoted sequence outside the native send flight is also outside the
RFC serial interval. -/
theorem seqInFlight_eq_false_of_outside_lift {M : Type} {a : Agreed} {p : List Event}
    {ie : IcmpError M} {una max pos : U64} {q : U32}
    (huna : (sndState a p).una = UInt32.ofNat una.val)
    (hnxt : (sndState a p).nxt = UInt32.ofNat max.val)
    (hq : ie.quotedSeq = some (UInt32.ofNat q.val))
    (huna_lt : una.val < 2 ^ 62)
    (ordered : una.val ≤ max.val) (_span : max.val - una.val ≤ 1073741826)
    (lift : seq.lift_seq una q = ok pos)
    (outside : pos.val < una.val ∨ max.val ≤ pos.val) :
    ie.seqInFlight a p = false := by
  by_cases flight : ie.seqInFlight a p = true
  · exfalso
    unfold IcmpError.seqInFlight at flight
    dsimp only at flight
    by_cases issued : (sndState a p).iss.isSome = true
    · rw [issued, ite_eq_left rfl, hq, huna, hnxt, Bool.and_eq_true] at flight
      obtain ⟨low, high⟩ := flight
      have hq_lt : q.val < 4294967296 := by scalar_tac
      have qRead : (UInt32.ofNat q.val).toNat = q.val :=
        UInt32.toNat_ofNat_of_lt' hq_lt
      have unaRead : (UInt32.ofNat una.val).toNat = una.val % 4294967296 := rfl
      have maxRead : (UInt32.ofNat max.val).toNat = max.val % 4294967296 := rfl
      rw [← TcpProtoSpec.SerialEquivalence.lt32_eq] at high
      unfold TcpProtoSpec.Before.lt32 at high
      simp only [Bool.and_eq_true, decide_eq_true_eq, UInt32.toNat_sub, qRead, maxRead,
        Nat.reducePow] at high
      have lowBound :
          (q.val + 4294967296 - una.val % 4294967296) % 4294967296 < 2147483648 := by
        unfold TcpProtoSpec.le32 at low
        rw [Bool.or_eq_true, beq_iff_eq] at low
        rcases low with equal | less
        · have same := congrArg UInt32.toNat equal
          rw [unaRead, qRead] at same
          omega
        · rw [← TcpProtoSpec.SerialEquivalence.lt32_eq] at less
          unfold TcpProtoSpec.Before.lt32 at less
          simp only [Bool.and_eq_true, decide_eq_true_eq, UInt32.toNat_sub, qRead, unaRead,
            Nat.reducePow] at less
          omega
      obtain ⟨out, run, value⟩ := ok_of_spec (lift_seq_spec una q huna_lt)
      rw [lift] at run
      have value' : pos.val = TcpLayerAcceptable.lifted una.val q.val :=
        (TcpLayerScoreboard.ok_inj run) ▸ value
      rw [value', TcpLayerAcceptable.lifted, TcpLayerAcceptable.dist, ite_eq_left lowBound] at outside
      omega
    · rw [ite_eq_right issued] at flight
      cases flight
  · exact Bool.eq_false_iff.mpr flight

/-- An out-of-flight quote is recorded without a path reduction. -/
theorem icmpPathMtuOk_snoc_of_outside_flight {M : Type} {cfg : LocalConfig} {a : Agreed}
    {tr : List (Entry M)} (old : IcmpPathMtuOk cfg a tr) (t : Nat) (ie : IcmpError M)
    (outside : ie.seqInFlight a (proj tr) = false) :
    IcmpPathMtuOk cfg a (tr ++ [.icmp t ie]) := by
  apply icmpPathMtuOk_append_icmp old t ie []
  · simp
  · simp [IcmpError.pathMtuFeedback, outside, guard, Option.bind]

/-- Hard ICMP restores a passive row to LISTEN and clears an active row.
Both paths retain settings and allocations and refresh the cold mask. -/
theorem hard_icmp_close_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) :
    ∃ after : conn.Conn B E,
      icmp.Conn.hard_icmp_close bR bM eR eM row =
        ok ((match row.incarnation.opened with | .Passive => true | .Active => false), after) ∧
      after.state = (match row.incarnation.opened with | .Passive => .Listen | .Active => .Closed) ∧
      after.settings = row.settings ∧ after.reports = row.reports ∧
      after.generation = row.generation ∧ after.ends = row.ends ∧
      after.send_buffer.storage = row.send_buffer.storage ∧ after.send_buffer.len = 0#usize ∧
      after.recv_buffer.storage = row.recv_buffer.storage ∧ after.recv_buffer.len = 0#usize ∧
      after.early.rows = row.early.rows ∧ after.early.len = 0#usize ∧
      ColdMaskSound after ∧
      (after.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 ∧
      after.reopen.saved = none ∧ after.reopen.from_tw = false ∧ after.tw_at_far = false := by
  unfold icmp.Conn.hard_icmp_close
  cases opened : row.incarnation.opened with
  | Active =>
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte,
      reduceCtorEq]
    have same : ({ row with incarnation.opened := .Active } : conn.Conn B E) = row := by
      rw [← opened]
    rw [same]
    obtain ⟨_, closed, _, run, shape, deferred, saved, fromTw, _⟩ :=
      TcpLayerTopTimersTickRow.close_row_spec bR bM eR eM row
    rw [run, bind_ok]
    simp only [ring.Ring.clear, assemble.Runs.clear, bind_ok]
    let cleared := { closed with
      send_buffer := { closed.send_buffer with start := 0#usize, len := 0#usize },
      recv_buffer := { closed.recv_buffer with start := 0#usize, len := 0#usize },
      early := { closed.early with len := 0#usize, dropped := 0#u64 } }
    obtain ⟨mask, refresh, kept⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec bR bM eR eM cleared
    rw [refresh, bind_ok]
    have sound := TcpLayerTopHandshakeConnSpecs.refresh_cold_mask_sound bR bM eR eM cleared mask refresh
    refine ⟨_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_, rfl, ?_, rfl, sound,
      kept.trans deferred, ?_, ?_, ?_⟩
    all_goals simp only [cleared, shape]
    · exact saved
    · exact fromTw
  | Passive =>
    simp only [bind_ok, uncurry_apply_pair, ↓reduceIte]
    have same : ({ row with incarnation.opened := .Passive } : conn.Conn B E) = row := by
      rw [← opened]
    rw [same]
    obtain ⟨_, listener, _, run, shape, deferred, _, fromTw, saved⟩ :=
      TcpLayerTopTimersTickRto.listen_again_spec bR bM eR eM row
    rw [run, bind_ok]
    obtain ⟨mask, refresh, kept⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec bR bM eR eM listener
    rw [refresh, bind_ok]
    have sound := TcpLayerTopHandshakeConnSpecs.refresh_cold_mask_sound bR bM eR eM listener mask refresh
    refine ⟨_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, sound,
      kept.trans deferred, by rw [shape]; exact saved, by rw [shape]; exact fromTw, ?_⟩ <;>
      rw [shape]

#print axioms hard_icmp_close_spec

/-- The native aborted SYN-SENT row with its buffers cleared. -/
def synSentAbortedRow {B E : Type} (row : conn.Conn B E)
    (reopen : conn.ReopenState) : conn.Conn B E :=
  { row with
    incarnation.state := .Closed
    owes := false
    incarnation.ack_owed := false
    changed := true
    incarnation.keep_alive_owed := .No
    incarnation.cold_mask := row.cold_mask &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW)
    incarnation.timers := conn.Timers.NONE
    incarnation.send := { row.send with fin := .None }
    incarnation.retrans.first_handoff := .None
    send_buffer := { row.send_buffer with start := 0#usize, len := 0#usize }
    recv_buffer := { row.recv_buffer with start := 0#usize, len := 0#usize }
    early := { row.early with len := 0#usize, dropped := 0#u64 }
    incarnation.keep_alive_at := seq.FAR
    incarnation.user_timeout_at := seq.FAR
    incarnation.tw_at_far := false
    reopen := reopen }

/-- A hard ICMP error on an active open clears the row and its buffers, then
refreshes the cold mask. Reports already recorded by the ICMP step survive. -/
theorem hard_icmp_close_active_exact {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (opened : row.incarnation.opened = .Active) (reset : row.reset = .None) :
    ∃ rs mask, rs.from_tw = false ∧
      icmp.Conn.hard_icmp_close bR bM eR eM row =
        ok (false, { synSentAbortedRow row rs with incarnation.cold_mask := mask }) ∧
      ColdMaskSound { synSentAbortedRow row rs with incarnation.cold_mask := mask } ∧
      (mask.val &&& conn.COLD_DEFERRED.val) = 0 := by
  unfold icmp.Conn.hard_icmp_close
  have same : ({ row with incarnation.opened := .Active } : conn.Conn B E) = row := by
    rw [← opened]
  simp only [opened, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, same]
  obtain ⟨rs, closed, _, close, shape, deferred, _, fromTw, _⟩ :=
    TcpLayerTopTimersTickRow.close_row_spec bR bM eR eM row
  rw [close, bind_ok]
  simp only [ring.Ring.clear, assemble.Runs.clear, bind_ok]
  let cleared := { closed with
    send_buffer := { closed.send_buffer with start := 0#usize, len := 0#usize },
    recv_buffer := { closed.recv_buffer with start := 0#usize, len := 0#usize },
    early := { closed.early with len := 0#usize, dropped := 0#u64 } }
  obtain ⟨mask, refresh, kept⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec bR bM eR eM cleared
  rw [refresh, bind_ok]
  have sound := TcpLayerTopHandshakeConnSpecs.refresh_cold_mask_sound bR bM eR eM cleared mask refresh
  have frame : cleared = synSentAbortedRow row rs := by
    simp only [cleared, shape, synSentAbortedRow, reset]
  exact ⟨rs, mask, fromTw, by rw [frame], by rw [← frame]; exact sound, kept.trans deferred⟩

#print axioms hard_icmp_close_active_exact

/-- An in-flight hard quote closes the active opening and keeps the report
recorded by the error handler. -/
theorem icmp_opening_hard_active_result {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (msg : fictionet_interface_datagrams.IcmpMessage) (v6 : Bool)
    (quotedSeq : U32) (total ihl : U16) (pos : U64)
    (kind : icmp.reading msg v6 = ok .Hard)
    (position : seq.lift_seq row.send.una quotedSeq = ok pos)
    (inFlight : row.send.una ≤ pos ∧ pos < row.send.max)
    (opening : row.state = .SynSent ∨ row.state = .SynReceived)
    (active : row.incarnation.opened = .Active) (reset : row.reset = .None) :
    let marked := (icmpQuoteDisposition row msg v6 .Hard).2
    ∃ rs mask,
      icmp.Conn.icmp_error_with_quote bR bM eR eM row msg v6 quotedSeq total ihl =
        ok (.Abort, marked) ∧
      icmp.Conn.hard_icmp_close bR bM eR eM marked =
        ok (false, { synSentAbortedRow marked rs with incarnation.cold_mask := mask }) ∧
      rs.from_tw = false ∧
      ColdMaskSound { synSentAbortedRow marked rs with incarnation.cold_mask := mask } ∧
      (mask.val &&& conn.COLD_DEFERRED.val) = 0 := by
  intro marked
  have received := icmp_quote_handled_without_path_reduction bR bM eR eM row msg v6 quotedSeq
    total ihl .Hard pos kind (Or.inl rfl) position inFlight
  have abort : (icmpQuoteDisposition row msg v6 .Hard).1 = .Abort := by
    rcases opening with state | state <;>
      simp [icmpQuoteDisposition, state]
  have markedActive : marked.incarnation.opened = .Active := active
  have markedReset : marked.reset = .None := reset
  obtain ⟨rs, mask, reopen, closed, sound, deferred⟩ :=
    hard_icmp_close_active_exact bR bM eR eM marked markedActive markedReset
  have disposition : icmpQuoteDisposition row msg v6 .Hard = (.Abort, marked) := by
    apply Prod.ext
    · exact abort
    · rfl
  exact ⟨rs, mask, received.trans (congrArg ok disposition), closed, reopen, sound, deferred⟩

#print axioms icmp_opening_hard_active_result

/-- Read the complete row written by a native SYN-SENT abort. -/
theorem abort_syn_sent_exact {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (hst : row.state = .SynSent) (hrst : row.reset = .None) :
    ∃ rs : conn.ReopenState, conn.ReopenState.NONE = rs ∧ rs.from_tw = false ∧
      user.Conn.abort bR bM eR eM row = ok (.Ok (), synSentAbortedRow row rs) ∧
      ((synSentAbortedRow row rs).cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 := by
  unfold user.Conn.abort user.Conn.abort_refusal
  simp only [hst, bind_ok, Bool.false_eq_true, ↓reduceIte, uncurry_apply_pair]
  have unchanged : ({ row with incarnation.state := .SynSent } : conn.Conn B E) = row := by
    rw [← hst]
  rw [unchanged]
  obtain ⟨rs, closed, empty, run, shape, noDeferred, _, fromTw, _⟩ :=
    TcpLayerTopTimersTickRow.close_row_spec bR bM eR eM row
  refine ⟨rs, empty, fromTw, ?_, ?_⟩
  · rw [run, bind_ok, shape, hrst]
    unfold ring.Ring.clear assemble.Runs.clear
    simp only [bind_ok, synSentAbortedRow, hrst]
  · rw [shape] at noDeferred
    exact noDeferred

theorem abort_syn_sent_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (hst : row.state = .SynSent) (hrst : row.reset = .None) :
    ∃ row2 : conn.Conn B E,
      user.Conn.abort bR bM eR eM row = ok (.Ok (), row2) ∧
      row2.state = .Closed ∧
      row2.owes = false ∧
      row2.ack_owed = false ∧
      row2.reset = .None ∧
      row2.timers = conn.Timers.NONE ∧
      row2.reports = row.reports ∧
      row2.generation = row.generation ∧
      row2.now = row.now ∧
      row2.ends = row.ends ∧
      row2.bound = row.bound ∧
      row2.ack_delay_ms = row.ack_delay_ms ∧
      row2.challenge = row.challenge ∧
      row2.keep_alive_ms = row.keep_alive_ms ∧
      row2.user_timeout_ms = row.user_timeout_ms ∧
      row2.idle = row.idle ∧
      row2.keep_alive_owed = conn.KeepAlive.No ∧
      row2.keep_alive_at = seq.FAR ∧
      row2.user_timeout_at = seq.FAR ∧
      row2.tw_at_far = false ∧
      row2.rtt_config = row.rtt_config ∧
      row2.send_buffer.storage = row.send_buffer.storage ∧
      row2.send_buffer.start = 0#usize ∧
      row2.send_buffer.len = 0#usize ∧
      row2.send.fin = conn.Fin.None ∧
      row2.recv_buffer.storage = row.recv_buffer.storage ∧
      row2.recv_buffer.start = 0#usize ∧
      row2.recv_buffer.len = 0#usize ∧
      row2.recv.next = row.recv.next ∧
      row2.recv.edge = row.recv.edge ∧
      row2.early.rows = row.early.rows ∧
      row2.early.len = 0#usize ∧
      row2.sacked = row.sacked ∧
      (row2.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 ∧
      row2.cold_mask = (row.cold_mask &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW)) := by
  obtain ⟨rs, _, _, run, noDeferred⟩ := abort_syn_sent_exact bR bM eR eM row hst hrst
  exact ⟨synSentAbortedRow row rs, run, rfl, rfl, rfl, hrst, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    noDeferred, rfl⟩

#print axioms abort_syn_sent_exact

end TcpLayerTopHandshakeIcmpSpecs
