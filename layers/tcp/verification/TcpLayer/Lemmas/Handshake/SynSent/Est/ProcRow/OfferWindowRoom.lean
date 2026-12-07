import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Handshake.Conn.Specs.UserTimeoutDeadlineSpec
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Base
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Seq.Max64
import TcpLayer.Effect.Ring.Room
import TcpLayer.Effect.Seq.Sub0
import TcpLayer.Effect.Conn.ReceiveWindow
import TcpLayer.Effect.Conn.Room
import TcpLayer.Effect.Conn.WindowOffered
import TcpLayer.Effect.Conn.WindowOfferedNearLimit

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopFrame
open TcpLayerTopHandshakeSynSentAgreedBase (NoProc)
open TcpLayerArrive (bind_ok_inv ok_inj)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentEstProcRow

/-! # SYN-SENT `<SYN,ACK>` to ESTABLISHED: the per-slot clauses of the new row

RFC 9293 section 3.10.7.3, SYN-SENT, fourth check: a `<SYN,ACK>` whose ACK
acknowledges our SYN moves the connection to ESTABLISHED ("If SND.UNA > ISS
(our SYN has been ACKed), change the connection state to ESTABLISHED, form
an ACK segment <SEQ=SND.NXT><ACK=RCV.NXT><CTL=ACK> and send it").

`synAck_procRowOk`: `ProcRowOk` of the row a bare `<SYN,ACK>` leaves, for the
record after it (`synAckInc`) and the call log with the arrival and its
reactions (`TcpLayerTopHandshakeSynSentEstOut.synAckRest`, here unfolded), given that row's `RowMatchesInc`
(`TcpLayerTopHandshakeSynSentEstBareRun.synAck_bare_run_rowMatchesInc`). The
new row owes its ACK (`owes`, `ack_owed`), which discharges the `DueInv`
clauses; the send side is SND.UNA = SND.NXT = SND.MAX = ISS + 1 with the
retransmission timer stopped; the receive window is offered from an empty
ring (`offer_window_room`).

* `closeCall_false_of_trace`: a log with no processed segment has no CLOSE
  while the connection lives on: RFC 9293 section 3.10.4 deletes the TCB on
  a CLOSE in SYN-SENT (`CloseCallOk`), so the FIN of a SYN-SENT row is
  `None` (`est_fin_none`).
* `window_offered_le`, `offer_window_room`: the window `offer_window` offers
  is at most the larger of the window already offered and the ring's room.
* `sackedBlocks_nil_of_noProc`: no SACK block is taken before a segment is
  processed, so the scoreboard of a SYN-SENT row is empty
  (`RowSackCong`).
-/

/-! ## No CLOSE in a SYN-SENT log -/

private theorem prefixesAux_mem_of_getElem? {α : Type} :
    ∀ (acc xs : List α) (k : Nat) (x : α),
      xs[k]? = some x → (acc ++ xs.take k, x) ∈ prefixesAux acc xs
  | _, [], _, _, hk => by cases hk
  | acc, a :: rest, 0, x, hk => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
    subst hk; simp [prefixesAux]
  | acc, a :: rest, k' + 1, x, hk => by
    simp only [List.getElem?_cons_succ] at hk
    simp only [prefixesAux, List.mem_cons]
    right
    have h := prefixesAux_mem_of_getElem? (acc ++ [a]) rest k' x hk
    simpa [List.append_assoc] using h

private theorem mem_prefixes_of_getElem? {α : Type} {xs : List α} {k : Nat} {x : α}
    (hk : xs[k]? = some x) : (xs.take k, x) ∈ prefixes xs :=
  prefixesAux_mem_of_getElem? [] xs k x hk

private theorem withPrefixAux_mem_of_getElem? :
    ∀ (acc xs : List Event) (k : Nat) (x : Event),
      xs[k]? = some x → (acc ++ xs.take k, x) ∈ withPrefixAux acc xs
  | _, [], _, _, hk => by cases hk
  | acc, a :: rest, 0, x, hk => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
    subst hk; simp [withPrefixAux]
  | acc, a :: rest, k' + 1, x, hk => by
    simp only [List.getElem?_cons_succ] at hk
    simp only [withPrefixAux, List.mem_cons]
    right
    have h := withPrefixAux_mem_of_getElem? (acc ++ [a]) rest k' x hk
    simpa [List.append_assoc] using h

/-- A log that records the deletion of the connection has ended. -/
theorem ended_of_closed {E : List (Entry Msg)} {t : Nat} {cause : CloseCause}
    (h : Entry.wire (.closed t cause) ∈ E) : ended (proj E) = true := by
  have hp : Event.closed t cause ∈ proj E := List.mem_filterMap.mpr ⟨_, h, rfl⟩
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hp
  unfold ended
  exact List.any_eq_true.mpr ⟨_, withPrefixAux_mem_of_getElem? [] _ j _ hj, rfl⟩

/-- Before any segment is processed the connection is at its start or in
SYN-SENT. -/
theorem phase_noProc (a : Agreed) {p : List Event} (h : NoProc p) :
    phase a p = .start ∨ phase a p = .synSent := by
  have hps := TcpLayerTopHandshakeSynSentAgreedBase.peerSyn_none_of_noProc h
  unfold phase established
  rw [hps]
  simp only [Option.isSome_none, Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem noProc_proj_take {E : List (Entry Msg)} (h : NoProc (proj E)) (i : Nat) :
    NoProc (proj (E.take i)) := by
  have hsplit : proj E = proj (E.take i) ++ proj (E.drop i) := by
    unfold proj
    rw [← List.filterMap_append, List.take_append_drop]
  rw [hsplit] at h
  exact TcpLayerTopHandshakeSynSentAgreedBase.noProc_append_left h

/-- RFC 9293 section 3.10.4, SYN-SENT: "Delete the TCB". A log with no
processed segment, a live connection, and a received segment after it holds
no CLOSE: a CLOSE there is answered by the deletion before the next input
(`CloseCallOk`), and that deletion ends the connection. -/
theorem closeCall_false_of_trace {a : Agreed} {E rest : List (Entry Msg)} {x : Rx}
    {m : RecvMore} {reopened : Bool}
    (huser : UserCallsStateOk a (E ++ Entry.received x m :: rest) reopened)
    (hclose : CloseCallOk a (E ++ Entry.received x m :: rest) reopened)
    (hnp : NoProc (proj E)) (hend : ended (proj E) = false) :
    E.any Entry.closeCall = false := by
  rw [List.any_eq_false]
  intro e he hc
  have hform : ∃ t, e = Entry.user t .close := by
    cases e with
    | user t c => cases c <;> simp_all [Entry.closeCall]
    | _ => simp [Entry.closeCall] at hc
  obtain ⟨t, rfl⟩ := hform
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp he
  have hilt : i < E.length := (List.getElem?_eq_some_iff.mp hi).1
  have hTi : (E ++ Entry.received x m :: rest)[i]? = some (Entry.user t .close) := by
    rw [List.getElem?_append_left hilt]; exact hi
  have htake : (E ++ Entry.received x m :: rest).take i = E.take i :=
    List.take_append_of_le_length (by omega)
  have hlive : connectionLive a ((E ++ Entry.received x m :: rest).take i) reopened = true := by
    have h := huser _ (mem_prefixes_of_getElem? hTi)
    simp only at h
    exact h.1
  have hph : phase a (proj ((E ++ Entry.received x m :: rest).take i)) = .start ∨
      phase a (proj ((E ++ Entry.received x m :: rest).take i)) = .synSent := by
    rw [htake]
    exact phase_noProc a (noProc_proj_take hnp i)
  obtain ⟨k, t', hk, hkc⟩ := (hclose.2 i t hTi hlive hph).1 (by simp; omega)
  unfold inResponse at hk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true] at hk
  obtain ⟨_, hall⟩ := hk
  rcases Nat.lt_or_ge k E.length with hkE | hkE
  · rw [List.getElem?_append_left hkE] at hkc
    have := ended_of_closed (List.mem_of_getElem? hkc)
    rw [hend] at this
    cases this
  · rcases Nat.lt_or_eq_of_le hkE with hkE | hkE
    · rcases hall E.length hkE with h | h
      · omega
      · rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at h
        simp [Entry.input] at h
    · subst hkE
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hkc
      simp at hkc

#print axioms closeCall_false_of_trace

section
variable {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-! ## The window `offer_window` offers -/

/-- `conn.Conn.window_offered` returns the window already offered or the
ring's room (RFC 9293 section 3.8.6.2.2, receiver SWS avoidance). -/
theorem window_offered_le (lw : PoolProofs.Lawful bR bM) (c : conn.Conn B E) {w : U64}
    (hbuf_le : c.recv_buffer.len.val ≤ (lw.view c.recv_buffer.storage).length)
    (h : conn.Conn.window_offered bR bM eR eM c = ok w) :
    w.val ≤ max (c.incarnation.recv.edge.val - c.incarnation.recv.next.val)
      ((lw.view c.recv_buffer.storage).length - c.recv_buffer.len.val) := by
  rewrite [conn.Conn.window_offered_eq] at h
  obtain ⟨kept, hk, h⟩ := bind_ok_inv h
  obtain ⟨room, hr, h⟩ := bind_ok_inv h
  have hkv : kept.val = c.incarnation.recv.edge.val - c.incarnation.recv.next.val := by
    rewrite [conn.Conn.receive_window_eq] at hk; simp only [TcpEffect.sub0_eq] at hk
    rw [← ok_inj hk]
    exact TcpLayerScoreboard.sat_val _ _
  have hrv : room.val ≤ (lw.view c.recv_buffer.storage).length - c.recv_buffer.len.val := by
    rewrite [conn.Conn.room_eq] at hr
    simp only [bind_ok, lw.as_ref, TcpEffect.room_lawful lw] at hr
    obtain ⟨rm, hrm, hrmv⟩ := TcpLayerAcceptable.ok_of_spec
      (UScalar.sub_spec (x := Slice.len (lw.view c.recv_buffer.storage)) (y := c.recv_buffer.len)
        (by simpa [Slice.len_val] using hbuf_le))
    rw [hrm] at hr
    simp only [bind_ok] at hr
    rw [← ok_inj hr, UScalar.cast_val_eq, ← Slice.len_val, ← hrmv.1]
    exact Nat.mod_le _ _
  have key : w = kept ∨ w = room ∨ w.val ≤ room.val := by
    split at h
    · exact Or.inl (ok_inj h).symm
    · obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      split at h
      · obtain ⟨_, -, h⟩ := bind_ok_inv h
        obtain ⟨_, -, h⟩ := bind_ok_inv h
        split at h
        · rewrite [conn.Conn.window_offered_near_limit_eq] at h
          obtain ⟨_, -, h⟩ := bind_ok_inv h
          obtain ⟨b, hb, h⟩ := bind_ok_inv h
          obtain ⟨sm, hsm, h⟩ := bind_ok_inv h
          obtain ⟨l, hl, h⟩ := bind_ok_inv h
          split at h
          · exact Or.inr (Or.inl (ok_inj h).symm)
          · rename_i hcap
            have hfin := h
            clear h
            right; right
            have hbv : b.val ≤ room.val := by
              simp only [TcpEffect.min64_eq, TcpEffect.lesser] at hb
              split at hb
              · cases ok_inj hb; exact Nat.le_refl _
              · rename_i hlt; cases ok_inj hb; have : ¬ room.val < _ := hlt; omega
            simp only [lift] at hsm
            cases ok_inj hsm
            have hlim : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
            have h1 : (1#u64 : U64).val ≤ seq.LIMIT.val := by simp [seq.LIMIT_eq]
            obtain ⟨l', hl', hl'v⟩ := TcpLayerAcceptable.ok_of_spec
              (UScalar.sub_spec (x := seq.LIMIT) (y := 1#u64) h1)
            rw [hl'] at hl
            have hll : l' = l := ok_inj hl
            subst hll
            have hcapv : ¬ (core.num.U64.saturating_add c.incarnation.recv.next b).val < l'.val := hcap
            rw [core.num.U64.saturating_add_val_eq] at hcapv
            obtain ⟨e, he, hfin⟩ := bind_ok_inv hfin
            have h2 : (2#u64 : U64).val ≤ seq.LIMIT.val := by simp [seq.LIMIT_eq]
            obtain ⟨e', he', he'v⟩ := TcpLayerAcceptable.ok_of_spec
              (UScalar.sub_spec (x := seq.LIMIT) (y := 2#u64) h2)
            rw [he'] at he
            have hee : e' = e := ok_inj he
            subst hee
            have hone : (1#u64 : U64).val = 1 := rfl
            have htwo : (2#u64 : U64).val = 2 := rfl
            by_cases hle : c.incarnation.recv.next.val ≤ e'.val
            · obtain ⟨w', hw', hw'v⟩ := TcpLayerAcceptable.ok_of_spec
                (UScalar.sub_spec (x := e') (y := c.incarnation.recv.next) hle)
              rw [hw'] at hfin
              have hww : w' = w := ok_inj hfin
              subst hww
              have hmax : UScalar.max .U64 = 18446744073709551615 := by
                simp only [UScalar.max, UScalarTy.numBits]; decide
              rw [hmax] at hcapv
              omega
            · exfalso
              have hs := UScalar.sub_equiv e' c.incarnation.recv.next
              rw [hfin] at hs
              obtain ⟨h1, -⟩ := hs
              omega
        · exact Or.inr (Or.inl (ok_inj h).symm)
      · exact Or.inl (ok_inj h).symm
  rcases key with rfl | rfl | hle
  · rw [hkv]; exact Nat.le_max_left _ _
  · exact le_trans hrv (Nat.le_max_right _ _)
  · exact le_trans (hle.trans hrv) (Nat.le_max_right _ _)

#print axioms window_offered_le

/-- `arrive.Conn.offer_window` on a row offering no window (RCV.WND = 0) sets
RCV.WND's edge to RCV.NXT plus the window `window_offered` gives, rounded down
to the scale and at most the largest scaled window: at most the ring's room and
at most 65535 * 2^Rcv.Wind.Shift (RFC 7323 section 2.3). -/
theorem offer_window_room (lw : PoolProofs.Lawful bR bM) (d d' : conn.Conn B E)
    (hbuf_le : d.recv_buffer.len.val ≤ (lw.view d.recv_buffer.storage).length)
    (hsh : d.incarnation.agreed.receive_shift.val ≤ 14)
    (he : d.incarnation.recv.edge = d.incarnation.recv.next)
    (h : arrive.Conn.offer_window bR bM eR eM d = ok d') :
    d'.incarnation.recv.next = d.incarnation.recv.next ∧
    d'.incarnation.recv.edge.val - d'.incarnation.recv.next.val ≤
      (lw.view d'.recv_buffer.storage).length - d'.recv_buffer.len.val ∧
    d'.incarnation.recv.edge.val - d'.incarnation.recv.next.val ≤
      65535 * 2 ^ d'.incarnation.agreed.receive_shift.val := by
  unfold arrive.Conn.offer_window at h
  obtain ⟨w, hw, h⟩ := bind_ok_inv h
  have hwle := window_offered_le bR bM eR eM lw d hbuf_le hw
  have hsh_lt : d.incarnation.agreed.receive_shift.val < UScalarTy.U64.numBits := by
    simp [UScalarTy.numBits]; omega
  obtain ⟨wsh, hwsh, h⟩ := bind_ok_inv h
  obtain ⟨wsh', hwsh', hwshv, -⟩ := TcpLayerAcceptable.ok_of_spec
    (UScalar.ShiftRight_spec w d.incarnation.agreed.receive_shift hsh_lt)
  rw [hwsh'] at hwsh
  obtain rfl := (ok_inj hwsh).symm
  obtain ⟨fld, hfld, h⟩ := bind_ok_inv h
  obtain ⟨fld', hfld', hfldv⟩ := TcpEffect.min64_exists wsh 65535#u64
  rw [hfld'] at hfld
  obtain rfl := (ok_inj hfld).symm
  obtain ⟨fsh, hfsh, h⟩ := bind_ok_inv h
  obtain ⟨fsh', hfsh', hfshv, -⟩ := TcpLayerAcceptable.ok_of_spec
    (UScalar.ShiftLeft_spec fld d.incarnation.agreed.receive_shift (UScalar.size .U64) hsh_lt rfl)
  rw [hfsh'] at hfsh
  obtain rfl := (ok_inj hfsh).symm
  obtain ⟨ed, hed, h⟩ := bind_ok_inv h
  have hedv := TcpLayerScoreboard.add_ok _ _ _ hed
  obtain ⟨mx, hmx, h⟩ := bind_ok_inv h
  obtain rfl := ok_inj h
  have h65 : (65535#u64 : U64).val = 65535 := rfl
  have hfle : fsh.val ≤ fld.val * 2 ^ d.incarnation.agreed.receive_shift.val := by
    rw [hfshv, Nat.shiftLeft_eq]
    exact Nat.mod_le _ _
  have hfw : fsh.val ≤ w.val := by
    refine le_trans hfle ?_
    rw [hfldv, hwshv, Nat.shiftRight_eq_div_pow]
    exact le_trans (Nat.mul_le_mul_right _ (Nat.min_le_left _ _)) (Nat.div_mul_le_self _ _)
  have hf65 : fsh.val ≤ 65535 * 2 ^ d.incarnation.agreed.receive_shift.val := by
    refine le_trans hfle (Nat.mul_le_mul_right _ ?_)
    rw [hfldv, h65]
    exact Nat.min_le_right _ _
  have hmxv : mx.val = max d.incarnation.recv.edge.val ed.val := by
    simp only [TcpEffect.max64_eq, TcpEffect.greater] at hmx
    split at hmx
    · rename_i hlt
      have hlt' : d.incarnation.recv.edge.val < ed.val := hlt
      rw [← ok_inj hmx]
      exact (Nat.max_eq_right (Nat.le_of_lt hlt')).symm
    · rename_i hlt
      have hlt' : ¬ d.incarnation.recv.edge.val < ed.val := hlt
      rw [← ok_inj hmx]
      exact (Nat.max_eq_left (Nat.le_of_not_lt hlt')).symm
  have hev : d.incarnation.recv.edge.val = d.incarnation.recv.next.val := by rw [he]
  refine ⟨rfl, ?_, ?_⟩
  · show mx.val - d.incarnation.recv.next.val ≤
      (lw.view d.recv_buffer.storage).length - d.recv_buffer.len.val
    rw [hmxv, hedv, hev]
    rw [hev, Nat.sub_self] at hwle
    omega
  · show mx.val - d.incarnation.recv.next.val ≤
      65535 * 2 ^ d.incarnation.agreed.receive_shift.val
    rw [hmxv, hedv, hev]
    omega

#print axioms offer_window_room

end

/-! ## Small facts -/

theorem u64_le_far (u : U64) : u.val ≤ seq.FAR.val := by
  have hfar : seq.FAR.val = 18446744073709551615 := by
    simp [seq.FAR_eq, core.num.U64.MAX, U64.rMax]
  have h := u.hBounds
  simp at h
  rw [hfar]
  omega

/-- The record events of one name name only it. -/
theorem names_map_conn (nm : Nat) (es : List (Entry Msg)) (f : Entry Msg → Tagged Msg) :
    ∀ n ∈ names (es.map fun e => HostEv.conn nm (f e)), n = nm := by
  induction es with
  | nil => intro n hn; cases hn
  | cons e es ih =>
    intro n hn
    simp only [List.map_cons, names, List.mem_cons] at hn
    rcases hn with h | h
    · exact h
    · exact ih n h

/-- Every run of a scoreboard of separated runs is nonempty. -/
theorem apart_pos : ∀ (b : TcpProtoSpec.SackRecovery.Board), TcpProtoSpec.SackRecovery.Apart b →
    ∀ r ∈ b, r.1 < r.2
  | [], _, r, hr => by cases hr
  | [q], h, r, hr => by
    rw [List.mem_singleton] at hr
    subst hr
    exact h
  | q :: q2 :: rest, h, r, hr => by
    rcases List.mem_cons.mp hr with rfl | hr
    · exact h.1
    · exact apart_pos (q2 :: rest) h.2.2 r hr

/-- RFC 2018 section 5.1: SACK blocks are read from processed ACKs only, so a
log with no processed segment holds none. -/
theorem sackedBlocks_nil_of_noProc {a : Agreed} {E : List (Entry Msg)} (h : NoProc (proj E)) :
    sackedBlocksSinceRto a E = [] := by
  induction E using List.reverseRecOn with
  | nil => rfl
  | append_singleton pre e ih =>
    have hsplit : proj (pre ++ [e]) = proj pre ++ proj [e] := by
      unfold proj; rw [List.filterMap_append]
    rw [hsplit] at h
    have hpre := ih (TcpLayerTopHandshakeSynSentAgreedBase.noProc_append_left h)
    rw [sackedBlocksSinceRto_snoc, hpre]
    cases e with
    | received r mm =>
      have hr : r.d.action ≠ .process := h r (by
        simp [rxs, proj, Entry.event?, Event.rx?, List.filterMap_append])
      simp [sackHistStep, hr]
    | _ => rfl

theorem ite_ecn_scaling (p : Prop) [Decidable p] (a : conn.Agreed) :
    (if p then { a with ecn := conn.Ecn.On } else a).scaling = a.scaling := by
  split <;> rfl

/-- RFC 6298 section 2.4 with RTO.min = 1 s and RTO.max = 60 s: a sample keeps
the timeout in range. -/
theorem observed_rto_range (before after : fictionet_core.rtt.Tcp)
    (cfg : fictionet_core.rtt.TcpConfig) (valid : (RttProofs.config cfg).Valid)
    (sample : RttSpec.Tcp.Sample)
    (config : cfg =
      { granularity := 1#u64, initial_rto := 1000#u64,
        minimum := 1000#u64, maximum := some 60000#u64 })
    (floor : 1000 ≤ before.rto.val) (cap : before.rto.val ≤ 60000)
    (run : RttProofs.tcp after = RttSpec.FiniteTcp.observe
      ⟨RttProofs.config cfg, valid⟩ (RttProofs.tcp before) sample) :
    1000 ≤ after.rto.val ∧ after.rto.val ≤ 60000 := by
  have timeout := congrArg (fun state : RttSpec.FiniteTcp.State => state.rto) run
  by_cases eligible : sample.Eligible
  · simp only [RttSpec.FiniteTcp.observe, eligible, ↓reduceIte, RttSpec.FiniteTcp.measure,
      RttSpec.Precision.timeout, config, RttProofs.config] at timeout
    change after.rto.val = min (2^64) (min 60000 (max 1000 _)) at timeout
    omega
  · simp only [RttSpec.FiniteTcp.observe, eligible, ↓reduceIte] at timeout
    change after.rto.val = before.rto.val at timeout
    omega

end TcpLayerTopHandshakeSynSentEstProcRow
