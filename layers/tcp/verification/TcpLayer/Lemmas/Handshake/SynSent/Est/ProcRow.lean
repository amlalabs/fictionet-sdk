import TcpLayer.Lemmas.Handshake.SynSent.Est.Text
import TcpLayer.Lemmas.Handshake.SynSent.Est.Facts
import TcpLayer.Lemmas.Handshake.SynSent.Est.Kept
import TcpLayer.Lemmas.Data.General.Go.React
import TcpLayer.Lemmas.Row.Sack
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

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopFrame
open TcpLayerTopDataGeneralProcRow
open TcpLayerTopHandshakeSynSentAgreedBase (NoProc)
open TcpLayerTopHandshakeEstRxTrace (estBurst estTail)
open TcpLayerTopHandshakeSynSentEstKept (synAckInc)
open TcpLayerArrive (bind_ok_inv ok_inj)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentEstProcRow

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

/-! ## The window `offer_window` offers -/

section
variable {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- `conn.Conn.window_offered` returns the window already offered or the
ring's room (RFC 9293 section 3.8.6.2.2, receiver SWS avoidance). -/
theorem window_offered_le (lw : PoolProofs.Lawful bR bM) (c : conn.Conn B E) {w : U64}
    (hbuf_le : c.recv_buffer.len.val ≤ (lw.view c.recv_buffer.storage).length)
    (h : conn.Conn.window_offered bR bM eR eM c = ok w) :
    w.val ≤ max (c.incarnation.recv.edge.val - c.incarnation.recv.next.val)
      ((lw.view c.recv_buffer.storage).length - c.recv_buffer.len.val) := by
  unfold conn.Conn.window_offered at h
  obtain ⟨kept, hk, h⟩ := bind_ok_inv h
  obtain ⟨room, hr, h⟩ := bind_ok_inv h
  have hkv : kept.val = c.incarnation.recv.edge.val - c.incarnation.recv.next.val := by
    unfold conn.Conn.receive_window seq.sub0 at hk
    rw [← ok_inj hk]
    exact TcpLayerScoreboard.sat_val _ _
  have hrv : room.val ≤ (lw.view c.recv_buffer.storage).length - c.recv_buffer.len.val := by
    unfold conn.Conn.room ring.Ring.room at hr
    simp only [bind_ok, lw.as_ref] at hr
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
        · unfold conn.Conn.window_offered_near_limit at h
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
              unfold seq.min64 at hb
              split at hb
              · cases ok_inj hb; exact Nat.le_refl _
              · rename_i hlt; cases ok_inj hb; have : ¬ room.val < _ := hlt; omega
            simp only [lift] at hsm
            cases ok_inj hsm
            have hlim : seq.LIMIT.val = 4611686018427387904 := by simp [seq.LIMIT]
            have h1 : (1#u64 : U64).val ≤ seq.LIMIT.val := by simp [seq.LIMIT]
            obtain ⟨l', hl', hl'v⟩ := TcpLayerAcceptable.ok_of_spec
              (UScalar.sub_spec (x := seq.LIMIT) (y := 1#u64) h1)
            rw [hl'] at hl
            have hll : l' = l := ok_inj hl
            subst hll
            have hcapv : ¬ (core.num.U64.saturating_add c.incarnation.recv.next b).val < l'.val := hcap
            rw [core.num.U64.saturating_add_val_eq] at hcapv
            obtain ⟨e, he, hfin⟩ := bind_ok_inv hfin
            have h2 : (2#u64 : U64).val ≤ seq.LIMIT.val := by simp [seq.LIMIT]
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
  obtain ⟨fld', hfld', hfldv⟩ := TcpLayerTopHandshakeConnSpecs.min64_spec wsh 65535#u64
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
    unfold seq.max64 at hmx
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
    simp [seq.FAR, core.num.U64.MAX, U64.rMax]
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

/-! ## The per-slot clauses of the new row -/

/-- `ProcRowOk` of the ESTABLISHED row `after` that a bare `<SYN,ACK>` with
an acceptable ACK leaves on the SYN-SENT row `row` of slot `at_` (the run of
`arrive_syn_sent` on the row at the arrival's clock), for the record after it
read under `a'` and the call log with the arrival and its reactions. The
clauses come from the relation before the arrival at that slot, the native
steps (`synAck_after_facts`, `synAck_offered_rowFacts`,
`synAck_offered_facts`), the estimator after `begin_data` and the ACK's
sample (`hobs`, as `synAck_ten` takes it), the SYN-SENT row's SACK history
(`hsack`), the new log's endpoint trace (`htr`, as `synAck_procOut` takes it,
for `est_fin_none`), and the new row's match (`hmatch'`). -/
theorem synAck_procRowOk {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {row after : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    {clock : U64} {a' : Agreed} {x : Rx} {m : RecvMore} {rtt : Option Nat}
    {cg : CongestionVars} {mss : Option U16} {ws : Option U8}
    {sack : fictionet_proto_tcp.segment.Permitted} {seg : arrive.Seg} {bytes : Slice U8}
    {shift : U8} {ack : U64} {rep : arrive.Reply} {dataRtt : fictionet_core.rtt.Tcp}
    -- the relation before the arrival, at the SYN-SENT row's slot
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l) (hNB : NotBeforeInv mem laws s cs l)
    (hslot : SlotSome mem s at_ row) (hcs : cs (slotRecordId at_ row) = init ++ [inc])
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hsack : TcpLayerTopRowSack.RowSackCong (runsLaw laws) row inc)
    (hst : row.state = .SynSent)
    (far : row.incarnation.recv_cold.early_fin = seq.FAR)
    (hhold : row.ecn.timer_hold = false)
    (hclock : row.now.val ≤ clock.val)
    -- the native run on the row at the arrival's clock
    (ackSet : ((seg.flags &&& arrive.ACK) != 0#u8) = true)
    (lifted : seq.lift_seq row.send.una seg.ack = ok ack)
    (good : ((ack <= row.send.iss) || (ack > row.send.max)) = false)
    (accepts : ((row.send.una < ack) && (ack <= row.send.max)) = true)
    (noRst : ((seg.flags &&& arrive.RST) != 0#u8) = false)
    (synSet : ((seg.flags &&& arrive.SYN) != 0#u8) = true)
    (room : ∀ v, arrive.Conn.send_mss_for mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { { row with now := clock } with owes := true } mss
      (core.option.Option.is_some seg.stamps) = ok v → v ≠ 0#u64)
    (hshift : shift = row.agreed.receive_shift)
    (hlt : seg.text.val < 4294967296) (hfit : seg.at.val + seg.text.val ≤ bytes.length)
    (hrun : arrive.Conn.arrive_syn_sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := clock } mss ws sack seg bytes
      shift = ok (rep, after))
    (hbare : TcpLayerTopHandshakeSynSentEstText.Textual seg = false)
    -- the estimator: `begin_data` (RFC 6298 section 5.7), then the ACK's sample if any
    (hdata : fictionet_core.rtt.Tcp.begin_data row.incarnation.rtt = ok dataRtt)
    (hobs : (rtt = none ∧ after.rtt = dataRtt) ∨
      ∃ (r : Nat) (obs : RttSpec.Tcp.Sample)
        (valid : (RttProofs.config row.incarnation.rtt_config).Valid),
        rtt = some r ∧ obs.Eligible ∧ obs.acknowledgedAt - obs.sentAt = r ∧
        RttProofs.tcp after.rtt = RttSpec.FiniteTcp.observe
          ⟨RttProofs.config row.incarnation.rtt_config, valid⟩ (RttProofs.tcp dataRtt) obs)
    -- the log before and after the arrival
    (hnp : NoProc inc.proto)
    (htr : ∀ net, network inc.pair = some net →
      EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 tcpEndpointConfig a'
        (entries inc.log ++ estBurst Msg x m rtt cg none) inc.start.isReopened)
    (hmatch' : RowMatchesInc (bufLaw laws) (runsLaw laws)
      (l ++ TcpLayerTopDataGeneralProcEvs.procEv (slotRecordId at_ row) inc.pair x m ::
        (estTail Msg x.t rtt cg none).map
          (TcpLayerTopDataGeneralGoReact.reactCall (slotRecordId at_ row)))
      (slotRecordId at_ row) after (synAckInc inc a' x m rtt cg none)) :
    ProcRowOk mem laws config key s'
      (l ++ TcpLayerTopDataGeneralProcEvs.procEv (slotRecordId at_ row) inc.pair x m ::
        (estTail Msg x.t rtt cg none).map
          (TcpLayerTopDataGeneralGoReact.reactCall (slotRecordId at_ row)))
      at_ after (synAckInc inc a' x m rtt cg none) := by
  ------------------------------------------------------------------
  -- The SYN-SENT row before the arrival.
  have hft : HasFourTuple row.state := by rw [hst]; trivial
  have hact : ActiveRowInc mem laws s cs l at_ row inc :=
    ⟨hslot, (by rw [hst]; intro h; cases h), (by rw [hcs]; simp), hm⟩
  have o_rwf := (hRows.slot_wf at_ row hslot).recv_ring
  have o_swf := (hRows.slot_wf at_ row hslot).send_ring
  have o_rcap := (hRows.slot_wf at_ row hslot).recv_storage
  have o_scap := (hRows.slot_wf at_ row hslot).send_storage
  have o_ecap := (hRows.slot_wf at_ row hslot).early_rows
  have o_kcap := (hRows.slot_wf at_ row hslot).sacked_rows
  have o_sack := (hRows.slot_wf at_ row hslot).sack_board
  have o_ad := (hRows.slot_wf at_ row hslot).ack_delay_le
  have o_ch := (hRows.slot_wf at_ row hslot).challenge_le
  have o_kam := (hRows.slot_wf at_ row hslot).keep_alive_ms_ok
  have o_utm := (hRows.slot_wf at_ row hslot).user_timeout_ms_ok
  have o_iff := (hRows.slot_wf at_ row hslot).idle_off_iff
  have o_four := (hRows.slot_wf at_ row hslot).connected
  obtain ⟨o_cyc, o_iu, o_un, o_nm, o_lim, o_span, -, -, -, o_rs14, -, -, -, -, -, -, o_valid, o_bnd,
    o_rlo, o_rhi, o_kaf, o_us, o_os, o_lh, o_tx, -, -, -, -, o_inc⟩ := o_four hft
  obtain ⟨-, -, -, o_gen⟩ := o_inc
  obtain ⟨o_rfin, o_rlen, o_max1, o_rsv, o_elen⟩ := (hRows.pre_sync_clean at_ row hslot).2.2 hst
  have hcfg := (hNB.rtt_min_floor at_ row hslot).2
  have shiftOk : shift.val ≤ 14 := by rw [hshift]; exact o_rs14
  -- RFC 9293 section 3.10.4: a CLOSE in SYN-SENT deletes the TCB, so the live
  -- SYN-SENT row has no FIN.
  have hfinR : row.send.fin = .None := by
    obtain ⟨net, hnet, -⟩ := (hR.1 (slotRecordId at_ row) hm.in_names).2.2.2.2.2.2.2.2 inc
      (by rw [hcs]; simp)
    have htr' := htr net hnet
    rw [TcpLayerTopHandshakeEstRxTrace.estBurst_eq_cons] at htr'
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, huser, -, -, -,
      -, -, -, -, -, -, -, -, -, -, -, hclose, -⟩ := htr'
    have hcc := closeCall_false_of_trace huser hclose hnp hm.not_ended
    by_contra hne
    have h1 := (hm.fin_called_iff hft).mp hne
    rw [hcc] at h1
    cases h1
  ------------------------------------------------------------------
  -- The native steps.
  obtain ⟨rfl, heardRow, agreedRow, masked, acked, offered, irs, nxt, hheard, hirsv, hnxtv, hagree,
    hmasked, hack1, hacked, hoffered, sound, -, lower, upper, stage, -⟩ :=
    TcpLayerTopHandshakeSynSentEstText.synAck_after_facts _ _ _ _ (bufLaw laws) (runsLaw laws)
      { row with now := clock } mss ws sack seg bytes shift ack ackSet lifted good accepts noRst
      synSet room shiftOk o_rfin o_elen far o_rwf hlt hfit hrun
  have hafter : after = offered := by
    unfold TcpLayerTopHandshakeSynSentEstText.SynAckTextStage at stage
    rw [hbare] at stage
    exact stage
  rw [← hafter] at hoffered sound lower upper
  obtain ⟨ours, smss, cgN, rttN, kact, hf, -⟩ :=
    TcpLayerTopHandshakeSynSentEstFacts.synAck_offered_rowFacts _ _ _ _ { row with now := clock }
      mss ws sack seg shift ack hst o_max1 good shiftOk o_valid o_bnd lifted hheard hagree hmasked
      hack1 rfl hacked hoffered
  obtain ⟨-, edge, -, -, o_recv, -, -, -, -, -, -, o_smss, o_ss, o_rsA, -, o_early, o_rbuf, -⟩ :=
    TcpLayerTopHandshakeSynSentEstRow.synAck_offered_facts _ _ _ _ { row with now := clock } mss ws
      sack seg shift ack shiftOk lifted hheard hagree hmasked hack1 rfl hacked hoffered
  -- SEG.ACK = ISS + 1 = SND.MAX: our SYN is the only octet sent and it is acknowledged.
  have hgood := good
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hgood
  have hack_gt : row.send.iss.val < ack.val := Nat.lt_of_not_le hgood.1
  have hack_le : ack.val ≤ row.send.max.val := Nat.le_of_not_lt hgood.2
  have hmaxv : row.send.max.val = ack.val := by omega
  -- The new row against the old one.
  have hA_st : after.state = .Established := hf.state
  have hA_una : after.send.una = ack := by
    show after.incarnation.send.una = ack; rw [hf.send]
  have hA_iss : after.send.iss = row.send.iss := by
    show after.incarnation.send.iss = _; rw [hf.send]
  have hA_max : after.send.max = row.send.max := by
    show after.incarnation.send.max = _; rw [hf.send]
  have hA_fin : after.send.fin = row.send.fin := by
    show after.incarnation.send.fin = _; rw [hf.send]
  have hA_win : after.send.window = core.convert.num.FromU64U16.from seg.window := by
    show after.incarnation.send.window = _; rw [hf.send]
  have hA_mwin : after.send.max_window = core.convert.num.FromU64U16.from seg.window := by
    show after.incarnation.send.max_window = _; rw [hf.send]
  have hA_next : after.send.next.val = ack.val := by
    show after.incarnation.send.next.val = _
    rw [hf.send]
    show (if row.incarnation.send.next < ack then ack else row.incarnation.send.next).val = ack.val
    split
    · rfl
    · rename_i h
      have h' : ¬ row.incarnation.send.next.val < ack.val := h
      have hn : row.incarnation.send.next.val ≤ row.incarnation.send.max.val := o_nm
      have hm' : row.incarnation.send.max.val = ack.val := hmaxv
      omega
  have hwinv : (core.convert.num.FromU64U16.from seg.window).val = seg.window.val := by
    have hb := seg.window.hBounds
    change (BitVec.setWidth 64 seg.window.bv).toNat = seg.window.bv.toNat
    rw [BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (by omega)
  have hwin16 : seg.window.val < 65536 := by have := seg.window.hBounds; simpa using this
  have hum : after.send.una.val = after.send.max.val := by rw [hA_una, hA_max]; omega
  have hune : after.send.una ≠ after.send.iss := by
    intro h
    have h1 := congrArg UScalar.val h
    rw [hA_una, hA_iss] at h1
    omega
  have hA_recv : after.recv = { row.recv with next := nxt, edge := edge, irs := irs, urgent := nxt } :=
    o_recv
  have hA_rnext : after.recv.next = nxt := by rw [hA_recv]
  have hA_irs : after.recv.irs = irs := by rw [hA_recv]
  have lower' : nxt.val ≤ after.recv.edge.val := lower
  have upper' : after.recv.edge.val ≤ nxt.val + 65535 * 2 ^ 14 := upper
  have hcyc : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; rfl
  have hlim : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
  have hseqb : seg.seq.val < 4294967296 := by have := seg.seq.hBounds; simpa using this
  have nxtBound : nxt.val < 2 ^ 34 := by omega
  have hA_rbuf : after.recv_buffer = row.recv_buffer := o_rbuf
  have hA_sbuf : after.send_buffer = row.send_buffer := hf.send_buffer
  have hA_early : after.early = row.early := o_early
  have hA_sacked : after.sacked = row.sacked := hf.sacked
  have hA_settings : after.settings = row.settings := hf.settings
  have hA_now : after.now = clock := hf.now
  have hA_idle : after.idle = row.idle := hf.idle
  have hA_kam : after.keep_alive_ms = row.keep_alive_ms := by
    show after.settings.keep_alive_ms = _; rw [hA_settings]
  have hA_utm : after.user_timeout_ms = row.user_timeout_ms := by
    show after.settings.user_timeout_ms = _; rw [hA_settings]
  have hA_gen : after.generation = row.generation := hf.generation
  have hA_cfg : after.rtt_config = row.rtt_config := hf.rtt_config
  have hA_owes : after.owes = true := hf.owes
  have hid : slotRecordId at_ after = slotRecordId at_ row := by
    unfold slotRecordId; rw [hA_gen]
  ------------------------------------------------------------------
  -- RCV.WND: offered from the empty receive ring (`offer_window`).
  have k0 := TcpLayerTopHandshakeSynSentEstRow.heard_kept _ _ _ _ _ _ _ hheard
  obtain ⟨a0, ha0, -, -, -, -, -, -, -, -, -, -, -, -, -, -, a_recv, -, -, -, -, -, -, -, a_rs,
      -, -, -, -, -, a_rbuf, -⟩ :=
    TcpLayerTopHandshakeConnOps.agree_spec _ _ _ _ _ mss ws seg.stamps sack shift shiftOk
  rw [hagree] at ha0
  obtain rfl := ok_inj ha0
  obtain ⟨mask, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result _ _ _ _ _ _ hmasked
  have k3 := TcpLayerTopHandshakeSynSentEstRow.syn_acked_kept _ _ _ _ _ acked seg hacked
  have recvA := k3.recv.trans a_recv
  have hdE : acked.incarnation.recv.edge = nxt := by rw [recvA]
  have hdN : acked.incarnation.recv.next = nxt := by rw [recvA]
  have hdbuf : acked.recv_buffer = row.recv_buffer :=
    k3.recv_buffer.trans (a_rbuf.trans k0.recv_buffer)
  have rsA : acked.incarnation.agreed.receive_shift.val ≤ 14 := by
    rw [k3.agreed]
    show (TcpLayerTopHandshakeSynSentEstRow.synAckAgreed agreedRow.incarnation.agreed
      agreedRow.incarnation.ecn.enabled seg.flags).receive_shift.val ≤ 14
    rw [TcpLayerTopHandshakeSynSentEstRow.synAckAgreed_receive_shift]
    exact a_rs
  obtain ⟨-, e_room, e_win⟩ := offer_window_room _ _ _ _ (bufLaw laws)
    { acked with incarnation := { acked.incarnation with ack_owed := true }, changed := true }
    after
    (by show acked.recv_buffer.len.val ≤ _; rw [hdbuf]; exact o_rwf.2.1)
    rsA
    (show acked.incarnation.recv.edge = acked.incarnation.recv.next by rw [hdE, hdN])
    hoffered
  ------------------------------------------------------------------
  -- The SACK scoreboard: empty before any processed segment.
  have hsackA : TcpLayerSackInv.SackBoardInv (runsLaw laws) after := by
    have hcov := hsack.sack_board hft
    unfold TcpLayerSackInv.SackBoardInv
    rw [hA_sacked]
    refine ⟨o_sack.len_le, o_sack.apart, fun y hy => ?_⟩
    exfalso
    have hpos := apart_pos _ o_sack.apart y hy
    obtain ⟨b, hb, -⟩ := hcov y hy y.1 (le_refl _) hpos
    rw [sackedBlocks_nil_of_noProc hnp] at hb
    cases hb
  -- The held runs: none.
  have hrunsA : TcpLayerSackInv.RunsInv (runsLaw laws) after.early after.recv.next.val
      (min after.recv.edge.val
        (after.recv.next.val +
          (((bufLaw laws).view after.recv_buffer.storage).length - after.recv_buffer.len.val))) := by
    have h0 : after.early.len = 0#usize := by rw [hA_early]; exact o_elen
    refine ⟨by rw [h0]; exact Nat.zero_le _, ?_, ?_⟩
    · rw [h0]; simp [TcpLayerSackInv.boardOf, TcpProtoSpec.SackRecovery.Apart]
    · intro y hy; rw [h0] at hy; simp [TcpLayerSackInv.boardOf] at hy
  ------------------------------------------------------------------
  -- The congestion state `opened` gives (RFC 5681 section 3.1).
  have hA_smss : after.incarnation.agreed.send_mss = smss := by
    rw [hf.agreed]
    unfold TcpLayerTopHandshakeSynSentEstRow.synAckAgreed
    exact (TcpLayerTopHandshakeSynSentEstRow.ite_ecn_fields _ _).1
  have hsmss : smss.val ≤ 65535 := by rw [← hA_smss]; omega
  obtain ⟨c0, hc0, hc0m, -, -, hc0r, -⟩ := TcpLayerTopHandshakeConnOps.congestion_opened_spec smss
    row.incarnation.send.iss (TcpLayerTopHandshakeSynSentEstFacts.repairOf sack) hsmss
  obtain rfl := ok_inj (hf.opened.symm.trans hc0)
  have hcg2 : after.congestion.mss = smss ∧ after.congestion.recover = row.send.iss := by
    show after.incarnation.congestion.mss = smss ∧
      after.incarnation.congestion.recover = row.incarnation.send.iss
    rw [hf.congestion]
    split <;> exact ⟨hc0m, hc0r⟩
  have hcwf : CongestionWf after.congestion after.cc.cubic := by
    unfold CongestionWf
    rw [hcg2.1, hcg2.2]
    exact ⟨hsmss, o_cyc, by omega⟩
  have htx : TxChecksumAndMtuOk after := by
    have e1 : after.ends = row.ends := hf.ends
    have e2 : after.tx_base_sum = row.tx_base_sum := hf.tx_base_sum
    have e3 : after.tx_max_len = row.tx_max_len := hf.tx_max_len
    unfold TxChecksumAndMtuOk
    rw [e1, e2, e3]
    exact o_tx
  ------------------------------------------------------------------
  -- The RTO after `begin_data` and the ACK's sample (RFC 6298 sections 2 and 5.7).
  have hrto : 1000 ≤ after.rtt.rto.val ∧ after.rtt.rto.val ≤ 60000 := by
    have o_rlo' : 1000 ≤ row.incarnation.rtt.rto.val := o_rlo
    have o_rhi' : row.incarnation.rtt.rto.val ≤ 60000 := o_rhi
    obtain ⟨t', ht', heq⟩ :=
      TcpLayerAcceptable.ok_of_spec (RttProofs.tcp_begin_data_spec row.incarnation.rtt)
    rw [hdata] at ht'
    obtain rfl := ok_inj ht'
    have hd : 1000 ≤ dataRtt.rto.val ∧ dataRtt.rto.val ≤ 60000 := by
      have hr := congrArg RttSpec.FiniteTcp.State.rto heq
      simp only [RttSpec.FiniteTcp.beginData, RttProofs.tcp] at hr
      cases hs : row.incarnation.rtt.short_syn_timeout <;> simp [hs] at hr <;> omega
    rcases hobs with ⟨-, he⟩ | ⟨r, obs, valid, -, -, -, hrun'⟩
    · rw [he]; exact hd
    · exact observed_rto_range dataRtt after.rtt row.incarnation.rtt_config valid obs hcfg hd.1
        hd.2 hrun'
  ------------------------------------------------------------------
  -- The idle timers (`heard`, `arm_idle`).
  obtain ⟨d_min, -, d_off, -⟩ := hNB.idle_deadlines_exact at_ row hslot
  have hidle : (after.keep_alive_from.val ≤ after.now.val ∧ after.last_heard.val ≤ after.now.val) ∧
      (after.user_timeout_at ≠ seq.FAR →
        after.user_timeout_ms ≠ seq.FAR ∧ HasFourTuple after.state ∧
        (after.send.una.val < after.send.max.val ∨
          (after.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ after.probes_unanswered.val))) ∧
      (after.timers.idle ≠ seq.FAR →
        IdleEligibleOrUserTimeoutActive after ∧
        ∃ t_arm, t_arm ≤ after.now.val ∧ t_arm < after.timers.idle.val) ∧
      (after.timers.idle.val = min after.keep_alive_at.val after.user_timeout_at.val ∧
        (after.keep_alive_ms = seq.FAR → after.keep_alive_owed = conn.KeepAlive.No) ∧
        (after.idle = conn.Idle.Off →
          after.keep_alive_at = seq.FAR ∧ after.user_timeout_at = seq.FAR ∧
          after.keep_alive_owed = conn.KeepAlive.No) ∧
        (after.idle = conn.Idle.On →
          after.keep_alive_at.val = keepAliveDeadline after ∧
          after.user_timeout_at.val = userTimeoutDeadline after) ∧
        KaOwedDue after) := by
    cases hidr : row.idle with
    | Off =>
      obtain ⟨e_lh, -, e_kao, e_kaf, e_ka, e_ut, e_idle⟩ := hf.idle_off hidr
      obtain ⟨f_ka, f_ut, f_kao⟩ := d_off hidr
      have ka' : after.keep_alive_at = seq.FAR := e_ka.trans f_ka
      have ut' : after.user_timeout_at = seq.FAR := e_ut.trans f_ut
      have kao' : after.keep_alive_owed = conn.KeepAlive.No := e_kao.trans f_kao
      have idle' : after.timers.idle = seq.FAR := UScalar.eq_of_val_eq
        ((congrArg UScalar.val e_idle).trans (d_min.trans (by rw [f_ka, f_ut, Nat.min_self])))
      have kaf' : after.keep_alive_from = row.keep_alive_from := e_kaf
      have lh' : after.last_heard = row.last_heard := e_lh
      refine ⟨⟨by rw [kaf', hA_now]; omega, by rw [lh', hA_now]; omega⟩, fun h => absurd ut' h,
        fun h => absurd idle' h, ⟨by rw [idle', ka', ut', Nat.min_self], fun _ => kao',
          fun _ => ⟨ka', ut', kao'⟩, fun h => ?_, KaOwedDue.of_no kao'⟩⟩
      rw [hA_idle, hidr] at h
      cases h
    | On =>
      obtain ⟨e_lh, e_pr, e_kao, e_kaf, e_idle, e_ka, e_ut⟩ := hf.idle_on hidr
      have kaf' : after.keep_alive_from = clock := e_kaf
      have lh' : after.last_heard = clock := e_lh
      have kao' : after.keep_alive_owed = conn.KeepAlive.No := e_kao
      have pr' : after.probes_unanswered = 0#u8 := e_pr
      have prv : after.probes_unanswered.val = 0 := by rw [pr']; rfl
      have ut_exact : after.user_timeout_at.val = userTimeoutDeadline after :=
        e_ut (fun _ => by
          show after.send.iss.val ≤ after.send.una.val
          rw [hA_iss, hA_una]; omega)
      have hut_far : userTimeoutDeadline after = seq.FAR.val := by
        unfold userTimeoutDeadline
        dsimp only
        split_ifs with h1 h2 h3 h4
        · rfl
        · rfl
        · exfalso; omega
        · exfalso; exact absurd h4.2 (by omega)
        · rfl
      have ut' : after.user_timeout_at = seq.FAR := UScalar.eq_of_val_eq (ut_exact.trans hut_far)
      have e_idle' : after.timers.idle.val = min after.keep_alive_at.val after.user_timeout_at.val :=
        e_idle
      have e_ka' : after.keep_alive_at.val = keepAliveDeadline after := e_ka
      refine ⟨⟨by rw [kaf', hA_now], by rw [lh', hA_now]⟩, fun h => absurd ut' h, fun hne => ?_,
        ⟨e_idle', fun _ => kao', fun h => ?_, fun _ => ⟨e_ka', ut_exact⟩, KaOwedDue.of_no kao'⟩⟩
      · have hi : after.timers.idle.val ≠ seq.FAR.val := fun h => hne (UScalar.eq_of_val_eq h)
        have hb1 := u64_le_far after.keep_alive_at
        have h1 : after.timers.idle.val = min after.keep_alive_at.val seq.FAR.val := by
          rw [e_idle', ut']
        have hka_ne : after.keep_alive_at.val < seq.FAR.val := by omega
        have hkam : after.keep_alive_ms ≠ seq.FAR := by
          intro hk
          have hkd : keepAliveDeadline after = seq.FAR.val := by
            unfold keepAliveDeadline
            dsimp only
            rw [ite_eq_left_of_eq_true _ _ (eq_true (Or.inl hk))]
          omega
        have hkd : min (after.keep_alive_from.val + after.keep_alive_ms.val) seq.FAR.val ≤
            keepAliveDeadline after := by
          unfold keepAliveDeadline
          dsimp only
          split_ifs with h1
          · exfalso
            rcases h1 with h | h | h | h
            · exact hkam h
            · simp [hA_st] at h
            · exact h (UScalar.eq_of_val_eq hum.symm)
            · simp [kao'] at h
          all_goals omega
        have hkam1 : 1 ≤ after.keep_alive_ms.val := by
          rcases o_kam with h | h
          · exact absurd (hA_kam.trans h) hkam
          · rw [hA_kam]; exact h.1
        have hkafv : after.keep_alive_from.val = after.now.val := by rw [kaf', hA_now]
        refine ⟨⟨hA_idle.trans hidr, Or.inl ⟨fun h => by rw [h] at hka_ne; omega, hkam, kao',
          Or.inl hA_st, UScalar.eq_of_val_eq hum.symm⟩⟩, after.now.val, le_refl _, ?_⟩
        omega
      · rw [hA_idle, hidr] at h
        cases h
  ------------------------------------------------------------------
  -- The match of the new row and the empty send flight.
  have hftA : HasFourTuple after.state := by rw [hA_st]; trivial
  have hmatchA : RowMatchesInc (bufLaw laws) (runsLaw laws)
      (l ++ TcpLayerTopDataGeneralProcEvs.procEv (slotRecordId at_ row) inc.pair x m ::
        (estTail Msg x.t rtt cg none).map
          (TcpLayerTopDataGeneralGoReact.reactCall (slotRecordId at_ row)))
      (slotRecordId at_ after) after (synAckInc inc a' x m rtt cg none) := by
    rw [hid]; exact hmatch'
  have hA_retrans : after.retrans.una_since = row.retrans.una_since ∧
      after.retrans.probe_since = seq.FAR ∧ after.retrans.r2_syn_ms = row.retrans.r2_syn_ms := by
    show after.incarnation.retrans.una_since = _ ∧ after.incarnation.retrans.probe_since = _ ∧
      after.incarnation.retrans.r2_syn_ms = _
    rw [hf.retrans]
    exact ⟨rfl, rfl, rfl⟩
  have hA_os : after.outstanding_since = row.outstanding_since := hf.outstanding_since
  ------------------------------------------------------------------
  exact {
    gen_mono := fun g hg => by
      rw [hA_gen]
      rw [toHostLog_append, TcpLayerTopRecoverable.names_append, List.mem_append] at hg
      rcases hg with hg | hg
      · exact hRows.gen_mono at_ row g hslot hg
      · have heq : tcpNameId { row := at_, generation := g } = slotRecordId at_ row := by
          simp only [toHostLog, TcpLayerTopDataGeneralProcEvs.procEv, names, List.mem_cons] at hg
          rcases hg with hg | hg
          · exact hg
          · rw [TcpLayerTopDataGeneralGoReact.toHostLog_reactCalls] at hg
            exact names_map_conn _ _ _ _ hg
        have hg' := congrArg fictionet_interface_streams.tcp.TcpName.generation (tcpNameId_inj heq)
        simp only at hg'
        rw [hg']
    cold_mask_sound := sound
    live_no_reset := fun _ => (show after.reset = row.reset from hf.reset).trans
      (hRows.live_no_reset at_ row hslot (by rw [hst]; intro h; cases h))
    live_no_close_report := fun _ => by
      rw [show after.reports = row.reports from hf.reports]
      exact hRows.live_no_close_report at_ row hslot (by rw [hst]; intro h; cases h)
    est_fin_none := fun _ => by rw [hA_fin]; exact hfinR
    est_recv_fin := fun _ => by rw [hA_recv]; exact o_rfin
    rx_shift_eq := by rw [hA_rbuf]; exact hRows.rx_shift_eq at_ row hslot
    retrans_limits_wf := by rw [hA_retrans.2.2]; exact hRows.retrans_limits_wf at_ row hslot
    syn_una_iss_sync := fun _ => ⟨fun h => (by
      rw [hA_st] at h
      rcases h with h | h <;> cases h), fun h => absurd h hune⟩
    ts_offset_sync := fun _ => by
      rw [show after.send_cold = row.send_cold from hf.send_cold,
        show after.ends = row.ends from hf.ends]
      exact hRows.ts_offset_sync at_ row hslot hft
    receive_shift_sync := fun _ => by
      have hrsA : after.agreed.receive_shift = (TcpLayerTopHandshakeSynSentEstFacts.agreeWs ws
          shift).2.1 := by
        show after.incarnation.agreed.receive_shift = _
        rw [hf.agreed, TcpLayerTopHandshakeSynSentEstRow.synAckAgreed_receive_shift]
      have hscA : after.agreed.scaling = (TcpLayerTopHandshakeSynSentEstFacts.agreeWs ws
          shift).2.2 := by
        show after.incarnation.agreed.scaling = _
        rw [hf.agreed]
        unfold TcpLayerTopHandshakeSynSentEstRow.synAckAgreed
        exact ite_ecn_scaling _ _
      rw [hA_st, hscA, hrsA]
      cases ws with
      | none => rfl
      | some w =>
        show shift.val = tcpShiftFor config.receive_bytes.val
        rw [hshift]; exact o_rsv
    pre_sync_clean := by
      rw [hA_st]
      exact ⟨fun h => (by cases h), fun h => (by cases h), fun h => (by cases h)⟩
    send_max_le_buf := fun _ => by
      have ht : textStart after = max ack.val (row.send.iss.val + 1) := by
        unfold textStart; rw [hA_una, hA_iss]
      rw [ht, hA_fin, hfinR, hA_max]
      simp only
      omega
    slot_wf := by
      refine ⟨by rw [hA_rbuf]; exact o_rwf, by rw [hA_sbuf]; exact o_swf,
        by rw [hA_rbuf]; exact o_rcap, by rw [hA_sbuf]; exact o_scap,
        by rw [hA_early]; exact o_ecap, by rw [hA_sacked]; exact o_kcap, hsackA, hrunsA,
        by show after.settings.ack_delay_ms.val ≤ 200; rw [hA_settings]; exact o_ad,
        by
          rw [show after.challenge = row.challenge from hf.challenge, hA_settings]
          exact o_ch,
        by rw [hA_kam]; exact o_kam, by rw [hA_utm]; exact o_utm,
        by rw [hA_idle, hA_kam, hA_utm]; exact o_iff,
        fun h => (by rw [hA_st] at h; cases h), fun h => (by rw [hA_st] at h; cases h),
        fun _ => ?_⟩
      have hv_iss : after.send.iss.val = row.send.iss.val := by rw [hA_iss]
      have hv_una : after.send.una.val = ack.val := by rw [hA_una]
      have hv_max : after.send.max.val = row.send.max.val := by rw [hA_max]
      have hv_win : after.send.window.val = seg.window.val := by rw [hA_win, hwinv]
      have hv_mwin : after.send.max_window.val = seg.window.val := by rw [hA_mwin, hwinv]
      have hv_irs : after.recv.irs.val = irs.val := by rw [hA_irs]
      have hv_rnext : after.recv.next.val = nxt.val := by rw [hA_rnext]
      have hv_us : after.retrans.una_since.val = row.retrans.una_since.val := by
        rw [hA_retrans.1]
      have hv_os : after.outstanding_since.val = row.outstanding_since.val := by rw [hA_os]
      have hv_now : after.now.val = clock.val := by rw [hA_now]
      exact ⟨by rw [hv_iss]; exact o_cyc, by omega, by omega, by omega, by omega,
        ⟨by rw [hA_fin, hfinR]; simp only [finRoom]; omega, by
          -- Our SYN acknowledged: SND.UNA = ISS + 1, where the queue already started.
          have hse := o_span.2
          have hI : isnRoom after = isnRoom row := by
            unfold isnRoom; rw [show after.incarnation.isn = row.incarnation.isn from hf.isn]
          rw [hI]
          unfold sendEnd textStart at hse ⊢
          rw [hA_una, hA_iss, hA_sbuf, hA_fin, hfinR]
          rw [hfinR] at hse
          dsimp only at hse ⊢
          omega⟩,
        by omega, by omega, o_ss, o_rsA, by omega, by omega, by omega, by omega, e_win,
        by omega, by rw [hA_cfg]; exact o_valid, hf.rtt_bounded, hrto.1, hrto.2, hidle.1.1,
        by omega, by omega, hidle.1.2, htx, hcwf,
        fun at' h => (by rw [hA_fin, hfinR] at h; cases h), e_room,
        Or.inl hA_retrans.2.1, hmatchA, by rw [hA_gen]; exact o_gen⟩
    rto_floor := fun hne => absurd (show after.timers.retransmit = seq.FAR from hf.retransmit) hne
    persist_floor := fun hne => by
      have hp : after.timers.persist = row.timers.persist := hf.persist
      rw [hp] at hne ⊢
      obtain ⟨t, h1, h2⟩ := hNB.persist_floor at_ row inc hact hne
      exact ⟨t, by rw [hA_now]; omega, h2⟩
    persist_at_una := fun _ => Or.inl (UScalar.eq_of_val_eq (by rw [hA_next, hA_una]))
    time_wait_exact := fun h => by rw [hA_st] at h; cases h
    time_wait_only := fun _ => by
      obtain ⟨t1, t2⟩ := hNB.time_wait_only at_ row hslot (by rw [hst]; intro h; cases h)
      exact ⟨(show after.timers.time_wait = row.timers.time_wait from hf.time_wait).trans t1,
        (show after.tw_at_far = row.tw_at_far from hf.tw_at_far).trans t2⟩
    user_timeout_valid := hidle.2.1
    idle_positive_and_eligible := hidle.2.2.1
    idle_deadlines_exact := hidle.2.2.2
    rtt_min_floor := by rw [hA_cfg]; exact hNB.rtt_min_floor at_ row hslot
    timers_wake_eq := by
      have hw : after.timers.wake.val = min seq.FAR.val (min after.timers.persist.val
          (min after.timers.time_wait.val (min after.timers.ack.val after.timers.idle.val))) :=
        hf.wake
      have hr : after.timers.retransmit = seq.FAR := hf.retransmit
      rw [hr]
      have b1 := u64_le_far after.timers.persist
      have b2 := u64_le_far after.timers.time_wait
      have b3 := u64_le_far after.timers.ack
      have b4 := u64_le_far after.timers.idle
      omega
    owed_conn_replies := fun _ => Or.inl hA_owes
    active_open_syn_due := fun h => by rw [hA_st] at h; cases h
    ack_deadline_armed := fun _ _ _ _ _ =>
      ⟨(by rw [hA_st]; intro h; cases h), (by rw [hA_st]; intro h; cases h),
        (by rw [hA_st]; intro h; cases h),
        Or.inl ⟨show after.ack_owed = true from hf.ack_owed, hA_owes⟩⟩
    unacked_rto_armed := fun t0 ht0 => by
      exfalso
      have hlt' : after.send.iss.val < after.send.max.val := by
        rw [hA_iss, hA_max]; omega
      obtain ⟨-, n_una, n_nxt, -⟩ := hmatchA.snd_sync hftA hlt'
      have heo : TcpProtoSpec.earliestOutstanding (synAckInc inc a' x m rtt cg none).agreed
          (synAckInc inc a' x m rtt cg none).proto = none := by
        show (if (sndState (synAckInc inc a' x m rtt cg none).agreed
              (synAckInc inc a' x m rtt cg none).proto).iss.isSome &&
            (sndState (synAckInc inc a' x m rtt cg none).agreed
              (synAckInc inc a' x m rtt cg none).proto).una !=
            (sndState (synAckInc inc a' x m rtt cg none).agreed
              (synAckInc inc a' x m rtt cg none).proto).nxt
          then some (sndState (synAckInc inc a' x m rtt cg none).agreed
            (synAckInc inc a' x m rtt cg none).proto).una else none) = none
        rw [n_una, n_nxt, hum]
        simp
      rw [heo] at ht0
      cases ht0
    unacked_retransmit_armed := fun hlt => absurd hlt (by omega)
    zwp_armed := fun _ _ _ => ⟨fun _ => Or.inl (Or.inl hA_owes), fun _ => Or.inl (Or.inl hA_owes)⟩
    fin_queued_progress := fun _ => Or.inl (Or.inl hA_owes)
    fin_queued_ready := fun _ _ _ _ => Or.inl hA_owes
    unsent_progress := fun _ _ _ _ => Or.inl (Or.inl hA_owes)
    pending_reset_tracked := fun _ => hA_owes
    pending_report_pullable := fun h => absurd hmatchA.no_pending_obl h
    from_tw_clear := by
      rw [show after.reopen = row.reopen from hf.reopen]
      cases h : row.reopen.from_tw
      · rfl
      · exfalso
        have h1 := (hRows.reopen_saved_sync at_ row inc hact h).1
        rw [hst] at h1
        cases h1
    ecn_hold_clock := fun _ _ h _ => by
      have h' : after.incarnation.ecn.timer_hold = true := h
      rw [hf.ecn] at h'
      rw [hhold] at h'
      cases h'
    fresh_isn := FreshIsnClock.of_state_eq hA_st ⟨nofun, nofun⟩ }

#print axioms synAck_procRowOk

end TcpLayerTopHandshakeSynSentEstProcRow
