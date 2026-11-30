import TcpLayerTopDataGeneralGoTakesText
import TcpLayerTopDataGeneralGoAckSnd
import TcpLayerTopDataGeneralClassify
import TcpLayerTopDataGeneralRxBridge
import TcpLayerTopCloseArriveAckSyncSpecSync
import TcpLayerTopCloseArriveAckSyncSpecStageDetail
import TcpLayerTopTimersRtoRfc
import TcpLayerTopDataProcPos

/-! # `snd_sync` of an open row after an ACK, from the Rust run (`TcpLayerTopDataGeneralGoAckSndRow`)

`go_snd_sync`: `RowMatchesInc.snd_sync` of the row `c'` an ACK left from an
open row `c` (`arrive_ack_with` answered `Go` with `c2`, and the later steps
left the send fields as `c2` has them), against the record's new last log.
It feeds `snd_sync_go` the facts of
`arrive_ack_with_sync_total_persist_spec` (through `take_window_go_facts`)
and the bounds it needs on the lifted line:

* `4294967296 ≤ SND.UNA`: `OpenEnv.iss_lo` and `OpenEnv.iss_le_una`
  (ISS ≥ `seq.CYCLE`);
* `SND.NXT - SND.UNA ≤ 2^30 + 2`: `OpenEnv.flight_le`;
* `MAX.SND.WND ≤ 1073725440`: `OpenEnv.max_window_le`;
* Snd.Wind.Shift in force is the row's send shift: a premise, which
  `TcpLayerTopDataGeneralEnvTrace.snd_shift_of_slot` gives from `HostReads`
  and the row match;
* the window is the last update's (`wnd.isSome`): `snd_sync`'s
  `synAcked` (ISS < SND.UNA) and `sndState_wnd_isSome_of_synAcked`.
-/

open Aeneas Aeneas.Std Result
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open fictionet_layer_tcp
open TcpLayerTopInv
open TcpLayerTopDataGeneralGoLog TcpLayerTopDataGeneralGoAckSnd
open TcpLayerTopDataGeneralClassify TcpLayerTopDataGeneralRxBridge
open TcpLayerAcceptable (lifted)

set_option autoImplicit false

namespace TcpLayerTopDataGeneralGoAckSndRow

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

private theorem ofNat32_lifted (base s : Nat) (hge : 4294967296 ≤ base) (hs : s < 4294967296) :
    UInt32.ofNat (lifted base s) = UInt32.ofNat s := by
  apply UInt32.toNat.inj
  simp only [UInt32.toNat_ofNat']
  have h2 : (2 : Nat) ^ 32 = 4294967296 := by decide
  rw [h2, TcpLayerTopDataProcPos.lifted_mod_eq base s hge hs, Nat.mod_eq_of_lt hs]

/-- `RowMatchesInc.snd_sync` of the row `c'` after an ACK that `arrive_ack_with`
answered `Go` (row `c2`), with `c'`'s send fields those of `c2`, on an
synchronized row whose SYN is acknowledged. The decoded window is
`SegRel.window`. -/
theorem go_snd_sync_open (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {x : Rx} {m : RecvMore}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hsa : c.send.iss.val < c.send.una.val)
    (hshift : sndShiftNow inc.agreed inc.proto = c.agreed.send_shift.val)
    (hseg : SegRel sg arv.segment)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hxa : x.arrival = arv) (hact : x.d.action = .process)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hsend : c'.send = c2.send) :
    let st := sndState (procInc inc [.received x m]).agreed (procInc inc [.received x m]).proto
    st.iss = some (UInt32.ofNat c'.send.iss.val) ∧
    st.una = UInt32.ofNat c'.send.una.val ∧
    st.nxt = UInt32.ofNat c'.send.max.val ∧
    st.synAcked = decide (c'.send.iss.val < c'.send.una.val) ∧
    st.maxWnd = c'.send.max_window.val ∧
    (∀ wl1 wl2 wnd, st.wnd = some (wl1, wl2, wnd) →
      wl1 = UInt32.ofNat c'.send.wl1.val ∧
      wl2 = UInt32.ofNat c'.send.wl2.val ∧
      st.effWnd = c'.send.window.val) := by
  have hft : HasFourTuple c.state := by
    rcases env.state with state | state | state | state | state | state <;> rw [state] <;> trivial
  have notTimeWait : c.state ≠ .TimeWait := by
    rcases env.state with state | state | state | state | state | state <;>
      rw [state] <;> intro same <;> cases same
  have hlim : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide
  have hcyc : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; rfl
  have hU : 4294967296 ≤ c.send.una.val := by
    have := env.iss_lo; have := env.iss_le_una; omega
  have hU2 : c.send.una.val < 2 ^ 62 := by
    have := env.una_le_max; have := env.max_lim; rw [hlim] at this; omega
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', hlift, hout, hin2, -, -, -, -, hwinp, -, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec iR iM eR eM lwB lwE
      c sg sack sack_len env.state env.cold env.send_buf env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst hs1 hs2
  -- SEG.ACK lifted against SND.UNA.
  have haw : sg.ack.val < 4294967296 := by have := sg.ack.hBounds; simpa using this
  have hackv : ack.val = lifted c.send.una.val sg.ack.val := by
    obtain ⟨ack', hack'', hackv⟩ := TcpLayerAcceptable.ok_of_spec
      (TcpLayerAcceptable.lift_seq_spec c.send.una sg.ack hU2)
    rw [hlift] at hack''
    obtain rfl := TcpLayerArrive.ok_inj hack''
    exact hackv
  -- `Go`: the ACK is in range.
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hr
    have hoor : ack.val < c.send.una.val - c.send.max_window.val ∨ c.send.max.val < ack.val := by
      omega
    exact absurd (hout hoor).1 (by intro h; cases h)
  obtain ⟨-, -, -, -, -, -, -, -, -, h2iss, h2una, h2max, -, h2mw, -, -⟩ := hin2 hrange
  obtain ⟨hupd0, hbelow, -, -⟩ := hwinp hrange
  -- SEG.SEQ lifted against RCV.NXT.
  have hR2 : c.recv.next.val < 2 ^ 62 := by have := env.next_lim; rw [hlim] at this; exact this
  obtain ⟨pos, hposr, hposv⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec c.recv.next sg.seq hR2)
  have hseq : sg.seq.val < 4294967296 := by have := sg.seq.hBounds; simpa using this
  have hxseg : x.seg = arv.segment := by show x.arrival.segment = _; rw [hxa]
  have hpos32 : UInt32.ofNat pos.val = x.seg.header.seq := by
    rw [hxseg, hseg.seq, hposv]
    exact ofNat32_lifted _ _ env.next_lo hseq
  have hack32 : UInt32.ofNat ack.val = x.seg.header.ack := by
    rw [hxseg, hseg.ack, hackv]
    exact ofNat32_lifted _ _ hU haw
  have hin : c.send.una.val ≤ ack.val →
      ((TcpProtoSpec.lt32 (UInt32.ofNat c.send.wl1.val) (UInt32.ofNat pos.val) ||
        (decide (UInt32.ofNat c.send.wl1.val = UInt32.ofNat pos.val) &&
         TcpProtoSpec.le32 (UInt32.ofNat c.send.wl2.val) (UInt32.ofNat ack.val))) = true →
        c2.send.window.val = sg.window.val * 2 ^ c.agreed.send_shift.val ∧
        c2.send.wl1 = pos ∧ c2.send.wl2 = ack) ∧
      ((TcpProtoSpec.lt32 (UInt32.ofNat c.send.wl1.val) (UInt32.ofNat pos.val) ||
        (decide (UInt32.ofNat c.send.wl1.val = UInt32.ofNat pos.val) &&
         TcpProtoSpec.le32 (UInt32.ofNat c.send.wl2.val) (UInt32.ofNat ack.val))) = false →
        c2.send.window.val = (if c.send.wl1 = pos ∧ c.send.wl2 = ack then c.send.window.val
          else c.send.window.val - (ack.val - c.send.una.val)) ∧
        c2.send.wl1 = c.send.wl1 ∧ c2.send.wl2 = c.send.wl2) := by
    intro hle
    obtain ⟨pos', hpos', hT, hF⟩ := hupd0 hle
    rw [hposr] at hpos'
    obtain rfl := TcpLayerArrive.ok_inj hpos'
    have noSynAck : ¬ (c.send.una = c.send.iss ∧ c.send.una.val < ack.val) := by
      rintro ⟨same, _⟩
      exact Nat.lt_irrefl _ (same ▸ hsa)
    exact ⟨fun h => hT (Or.inr h), hF noSynAck⟩
  have hfacts := take_window_go_facts (wv := sg.window.val) hpos32 hack32 hin hbelow
  dsimp only at hfacts
  obtain ⟨hupd, hkeep⟩ := hfacts
  have hiss_max : c.send.iss.val < c.send.max.val := by have := env.una_le_max; omega
  have hw_lt : sg.window.val < 65536 := by have := sg.window.hBounds; simpa using this
  have hxwin : x.seg.header.window.toNat = sg.window.val := by
    rw [hxseg, hseg.window]
    simp only [UInt16.toNat_ofNat']
    have h2 : (2 : Nat) ^ 16 = 65536 := by decide
    rw [h2]
    exact Nat.mod_eq_of_lt hw_lt
  rw [hackv] at hupd hkeep hrange
  obtain ⟨iss, una, nxt, acked, maxWnd, window, -⟩ :=
    snd_sync_go (es := []) (aw := sg.ack.val) (wv := sg.window.val) hm hft
    notTimeWait (by simp) hiss_max (Or.inl hsa) hU env.una_le_max
    env.flight_le
    env.max_window_le hshift env.peer_syn hact (by rw [hxseg]; exact hack)
    (by rw [hxseg]; exact hsyn) (by rw [hxseg]; exact hseg.ack) haw hxwin hrange.1 hrange.2
    (by rw [hsend]; exact h2iss) (by rw [hsend]; exact h2max)
    (by rw [hsend, h2una, ← hackv]; by_cases h : c.send.una.val < ack.val <;> simp [h])
    (by rw [hsend]; exact h2mw)
    (fun h1 h2 => by rw [hsend]; exact hupd h1 h2)
    (fun h => by rw [hsend]; exact hkeep h)
  exact ⟨iss, una, nxt, acked, maxWnd, window⟩

/-- `RowMatchesInc.snd_sync` of the row `c'` after an ACK that `arrive_ack_with`
answered `Go` (row `c2`), with `c'`'s send fields those of `c2`, on an
ESTABLISHED row whose SYN is acknowledged. The decoded window is
`SegRel.window`. -/
theorem go_snd_sync (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {x : Rx} {m : RecvMore}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (_hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state)
    (hsa : c.send.iss.val < c.send.una.val)
    (hshift : sndShiftNow inc.agreed inc.proto = c.agreed.send_shift.val)
    (hseg : SegRel sg arv.segment)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hxa : x.arrival = arv) (hact : x.d.action = .process)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hsend : c'.send = c2.send) :
    HasFourTuple c'.state → c'.send.iss.val < c'.send.max.val →
    let st := sndState (procInc inc [.received x m]).agreed (procInc inc [.received x m]).proto
    st.iss = some (UInt32.ofNat c'.send.iss.val) ∧
    st.una = UInt32.ofNat c'.send.una.val ∧
    st.nxt = UInt32.ofNat c'.send.max.val ∧
    st.synAcked = decide (c'.send.iss.val < c'.send.una.val) ∧
    st.maxWnd = c'.send.max_window.val ∧
    (c'.state ≠ .TimeWait →
      ∀ wl1 wl2 wnd, st.wnd = some (wl1, wl2, wnd) →
        wl1 = UInt32.ofNat c'.send.wl1.val ∧
        wl2 = UInt32.ofNat c'.send.wl2.val ∧
        st.effWnd = c'.send.window.val) ∧
    (c'.state ≠ .TimeWait →
      WndUnsetSync c'.send.wl1 c'.recv.irs c'.send.wl2 c'.send.iss
        (peerSyn (procInc inc [.received x m]).proto) st.wnd) := by
  intro _ _
  obtain ⟨iss, una, nxt, acked, maxWnd, window⟩ :=
    go_snd_sync_open (m := m) lwB lwE env hm hsa hshift hseg hsyn hack hxa hact hgo hsend
  have hft : HasFourTuple c.state := TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple _hest
  have hiss_max : c.send.iss.val < c.send.max.val := by have := env.una_le_max; omega
  have hwnd_some : (sndState inc.agreed inc.proto).wnd.isSome = true := by
    obtain ⟨-, -, -, hsa', -⟩ := hm.snd_sync hft hiss_max
    exact TcpLayerTopTimersRtoRfc.sndState_wnd_isSome_of_synAcked _ _
      (by rw [hsa']; exact decide_eq_true hsa)
  exact ⟨iss, una, nxt, acked, maxWnd, fun _ => window,
    wnd_none_clause (wnd_isSome_procInc (es := []) (fun _ h => by cases h) hwnd_some)⟩

#print axioms go_snd_sync

/-- The accepted ACK sets the native SND.UNA to the number the log
records. Both sides keep their ISS and send ceiling, and the native
ACK stage keeps the last send time. Its lifted ACK determines the
log's advancing and same-ACK checks. -/
theorem go_ack_sender_log
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {sg : arrive.Seg} {x : Rx}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (synSent : c.send.iss.val < c.send.max.val)
    (segment : SegRel sg x.seg) (processed : x.d.action = .process)
    (ackFlag : x.seg.header.flags.ack = true)
    (ackRun : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2)) :
    (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat c2.send.una.val ∧
    (sndState inc.agreed (inc.proto ++ [.received x])).iss.isSome = true ∧
    (sndState inc.agreed (inc.proto ++ [.received x])).nxt = UInt32.ofNat c.send.max.val ∧
    c2.send.iss = c.send.iss ∧ c2.send.max = c.send.max ∧
    c2.last_send = c.last_send ∧
    ∃ ack : U64,
      seq.lift_seq c.send.una sg.ack = ok ack ∧
      c2.send.una = (if c.send.una.val < ack.val then ack else c.send.una) ∧
      c.send.una.val - c.send.max_window.val ≤ ack.val ∧
      ack.val ≤ c.send.max.val ∧
      acksNew inc.agreed inc.proto x = decide (c.send.una.val < ack.val) ∧
      (x.seg.header.ack = UInt32.ofNat c.send.una.val ↔ ack = c.send.una) ∧
      TcpLayerTopCloseArriveAckSyncSpec.AckStall c c2 ack ∧
      ∃ row : conn.Conn B E, c2.congestion = row.congestion ∧
        TcpLayerTopCloseArriveAckSyncSpec.AckSackStage iR iM eR eM lwE c row sg ack sack_len := by
  have width : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega
  have unaLimit : c.send.una.val < seq.LIMIT.val :=
    Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  have issLimit : c.send.iss.val < seq.LIMIT.val :=
    Nat.lt_of_le_of_lt env.iss_le_una unaLimit
  obtain ⟨ack, step, row, run, lifted, outside, inside, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec
      _ _ _ _ lwB lwE c sg sack sack_len env.state env.cold
      env.send_buf env.sacked env.iss_lo issLimit env.iss_le_una env.una_le_max
      (Nat.le_of_lt env.max_lim) unaLimit env.next_lim env.send_shift env.cong
      env.rtt_valid env.rtt_bounded width
  rw [ackRun] at run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj run)
  have inRange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧
      ack.val ≤ c.send.max.val := by
    by_contra excluded
    have bad := (outside (by omega :
      ack.val < c.send.una.val - c.send.max_window.val ∨ c.send.max.val < ack.val)).1
    cases bad
  obtain ⟨_, _, _, _, _, _, _, _, _, iss, una, max,
    _, _, _, _, _, _, _, _, _, _, _, _, lastSend, _⟩ := inside inRange
  have unaBound : c.send.una.val < 2 ^ 62 := by
    rw [show seq.LIMIT.val = 2 ^ 62 by unfold seq.LIMIT; decide] at unaLimit
    exact unaLimit
  obtain ⟨target, computed, position⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec c.send.una sg.ack unaBound)
  have eqAck := TcpLayerArrive.ok_inj (computed.symm.trans lifted)
  subst target
  have cycle : 4294967296 ≤ c.send.una.val := by
    rw [← show seq.CYCLE.val = 4294967296 by unfold seq.CYCLE; rfl]
    exact Nat.le_trans env.iss_lo env.iss_le_una
  have wireBound : sg.ack.val < 4294967296 := sg.ack.hBounds
  have four : HasFourTuple c.state := by
    rcases env.state with state | state | state | state | state | state <;> rw [state] <;> trivial
  obtain ⟨logAdvances, logIss, logNext, logUna⟩ :=
    TcpLayerTopDataGeneralGoAckSnd.snd_after_lifted_ack hm four synSent cycle
      env.una_le_max env.flight_le env.max_window_le processed ackFlag segment.ack wireBound
      (by rw [← position]; exact inRange.1) (by rw [← position]; exact inRange.2)
  have finalUna : UInt32.ofNat c2.send.una.val =
      UInt32.ofNat (if c.send.una.val < ack.val then ack.val else c.send.una.val) := by
    rw [una]
    split <;> rfl
  rw [← position] at logAdvances logUna
  have wireSame : x.seg.header.ack = UInt32.ofNat c.send.una.val ↔ ack = c.send.una := by
    rw [segment.ack]
    obtain ⟨_, _, _, _, same⟩ := TcpLayerTopDataGeneralGoAckSeq.lifted_ack_cmp
      c.send.una.val c.send.max.val c.send.max_window.val sg.ack.val cycle env.una_le_max
      (by have := env.flight_le; omega) env.max_window_le wireBound
      (by rw [← position]; exact inRange.1) (by rw [← position]; exact inRange.2)
    rw [← position] at same
    exact same.trans ⟨UScalar.eq_of_val_eq, fun h => congrArg UScalar.val h⟩
  obtain ⟨step, final, row, run, _, stage, stall, _, _, _, congestion, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sack_stage_spec
      _ _ _ _ lwB lwE c sg sack sack_len ack lifted inRange env.state env.cold
      env.send_buf env.sacked env.iss_lo issLimit env.iss_le_una env.una_le_max
      (Nat.le_of_lt env.max_lim) unaLimit env.next_lim env.send_shift env.cong
      env.rtt_valid env.rtt_bounded width
  rw [ackRun] at run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj run)
  exact ⟨logUna.trans finalUna.symm, by rw [logIss]; rfl,
    logNext, iss, max, lastSend, ack, lifted, una, inRange.1, inRange.2, logAdvances, wireSame, stall, row,
    congestion, stage⟩

#print axioms go_ack_sender_log

/-- The processed ACK establishes the log when our SYN was already
acknowledged or the ACK advances SND.UNA. -/
theorem established_after_processed_ack
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (four : HasFourTuple c.state) (synSent : c.send.iss.val < c.send.max.val)
    (notSyn : x.seg.header.flags.syn = false) (ackFlag : x.seg.header.flags.ack = true)
    (processed : x.d.action = .process) :
    established inc.agreed (inc.proto ++ [.received x]) =
      (established inc.agreed inc.proto || acksNew inc.agreed inc.proto x) := by
  obtain ⟨iss, una, _, syn, _⟩ := hm.snd_sync four synSent
  have hasIss : (sndState inc.agreed inc.proto).iss.isSome = true := by rw [iss]; rfl
  have advances := TcpLayerTopCloseArriveOpenFinRfc.acksNew_iff_process_ack _ _ _
    processed ackFlag hasIss
  unfold established
  rw [(TcpLayerTopDataProcSnd.nonSyn_observers_snoc_rx inc.agreed _ _ notSyn).1,
    env.peer_syn, TcpLayerTopCloseArriveOpenFinRfc.sndState_snoc_received_process_ack _ _ _
      processed ackFlag hasIss]
  dsimp only
  simp only [Bool.true_and, ← advances]
  by_cases acked : c.send.iss.val < c.send.una.val
  · simp [syn, acked]
  · have equal : c.send.una = c.send.iss := UScalar.eq_of_val_eq (by
      have := env.iss_le_una
      omega)
    simp only [iss, una, equal, beq_self_eq_true, Bool.true_and]

#print axioms established_after_processed_ack

/-- The log's zero-window test for a processed same or old ACK agrees
with the send windows the native row had and has after the ACK. -/
theorem zeroWindowRegime_nonadvancing_go
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {sg : arrive.Seg} {x : Rx}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (synSent : c.send.iss.val < c.send.max.val)
    (shift : c.send.iss.val < c.send.una.val →
      sndShiftNow inc.agreed inc.proto = c.agreed.send_shift.val)
    (segment : SegRel sg x.seg)
    (notSyn : x.seg.header.flags.syn = false) (ackFlag : x.seg.header.flags.ack = true)
    (processed : x.d.action = .process) (notNew : acksNew inc.agreed inc.proto x = false)
    (m : RecvMore)
    (run : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2)) :
    (zeroWindowRegime inc.agreed inc.proto ||
      zeroWindowRegime inc.agreed (inc.proto ++ [.received x])) =
      decide (c.send.iss.val < c.send.una.val ∧
        (c.send.window = 0#u64 ∨ c2.send.window = 0#u64)) := by
  have four : HasFourTuple c.state := by
    rcases env.state with state | state | state | state | state | state <;> rw [state] <;> trivial
  have notWait : c.state ≠ .TimeWait := by
    rcases env.state with state | state | state | state | state | state <;>
      rw [state] <;> intro equal <;> cases equal
  obtain ⟨logIss, _, _, logSyn, _, logWnd, -⟩ := hm.snd_sync four synSent
  have hasIss : (sndState inc.agreed inc.proto).iss.isSome = true := by rw [logIss]; rfl
  have staysAcked : (sndState inc.agreed (inc.proto ++ [.received x])).synAcked =
      (sndState inc.agreed inc.proto).synAcked := by
    have compare := (TcpLayerTopCloseArriveOpenFinRfc.acksNew_iff_process_ack _ _ _
      processed ackFlag hasIss).symm.trans notNew
    rw [TcpLayerTopCloseArriveOpenFinRfc.sndState_snoc_received_process_ack _ _ _
      processed ackFlag hasIss]
    dsimp only
    simp only [compare, Bool.and_false, Bool.or_false]
  have zero_of_window {p : List Event} {window : U64}
      (acked : (sndState inc.agreed p).synAcked = true)
      (sync : ∀ wl1 wl2 wnd, (sndState inc.agreed p).wnd = some (wl1, wl2, wnd) →
        (sndState inc.agreed p).effWnd = window.val) :
      zeroWindowRegime inc.agreed p = decide (window = 0#u64) := by
    obtain ⟨⟨wl1, wl2, wnd⟩, known⟩ := Option.isSome_iff_exists.mp
      (TcpLayerTopTimersRtoRfc.sndState_wnd_isSome_of_synAcked _ _ acked)
    unfold zeroWindowRegime adoptedZero effectiveWindow
    dsimp only
    rw [acked, known]
    simp only [Bool.true_and, Option.map_some, Option.any_some, sync _ _ _ known]
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    exact ⟨fun value => UScalar.eq_of_val_eq value, congrArg UScalar.val⟩
  by_cases acked : c.send.iss.val < c.send.una.val
  · have known : (sndState inc.agreed inc.proto).synAcked = true := by
      rw [logSyn]; exact decide_eq_true acked
    obtain ⟨_, _, _, _, _, sync⟩ := go_snd_sync_open (m := m) lwB lwE env hm acked (shift acked)
      (arv := x.arrival) segment notSyn ackFlag rfl processed run rfl
    have proto : (procInc inc [.received x m]).proto = inc.proto ++ [.received x] := by
      rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc]
      exact List.append_nil _
    have afterWindow (wl1 wl2 : UInt32) (wnd : Nat)
        (given : (sndState inc.agreed (inc.proto ++ [.received x])).wnd = some (wl1, wl2, wnd)) :
        (sndState inc.agreed (inc.proto ++ [.received x])).effWnd = c2.send.window.val := by
      have facts := sync
      rw [proto, show (procInc inc [.received x m]).agreed = inc.agreed from rfl]
        at facts
      exact (facts wl1 wl2 wnd given).2.2
    rw [zero_of_window known (fun a b w h => (logWnd notWait a b w h).2.2),
      zero_of_window (staysAcked.trans known) afterWindow]
    by_cases beforeZero : c.send.window = 0#u64 <;>
      by_cases afterZero : c2.send.window = 0#u64 <;> simp [acked, beforeZero, afterZero]
  · have known : (sndState inc.agreed inc.proto).synAcked = false := by
      rw [logSyn]; exact decide_eq_false acked
    simp only [zeroWindowRegime, staysAcked, known, Bool.false_and, Bool.or_self,
      acked, false_and, decide_false]

/-- The stall clock and count after the ACK, stated in terms of the receive
event's new-data and zero-window tests. -/
theorem ackStall_matches_log
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {sg : arrive.Seg} {x : Rx} {ack : U64}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (synSent : c.send.iss.val < c.send.max.val)
    (shift : c.send.iss.val < c.send.una.val →
      sndShiftNow inc.agreed inc.proto = c.agreed.send_shift.val)
    (segment : SegRel sg x.seg) (notSyn : x.seg.header.flags.syn = false)
    (ackFlag : x.seg.header.flags.ack = true) (processed : x.d.action = .process)
    (time : x.t = c.now.val) (m : RecvMore)
    (run : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (advanceLog : acksNew inc.agreed inc.proto x = decide (c.send.una.val < ack.val))
    (una : c2.send.una = (if c.send.una.val < ack.val then ack else c.send.una))
    (max : c2.send.max = c.send.max) (bound : ack.val ≤ c.send.max.val)
    (stall : TcpLayerTopCloseArriveAckSyncSpec.AckStall c c2 ack) :
    let probe := x.seg.header.flags.ack && x.d.action == .process &&
      (zeroWindowRegime inc.agreed inc.proto ||
        zeroWindowRegime inc.agreed (inc.proto ++ [.received x]))
    (acksNew inc.agreed inc.proto x = true →
      c.send.una.val < c2.send.una.val ∧ c2.send.una.val ≤ c.send.max.val ∧
      (c2.send.una.val < c2.send.max.val → c2.retrans.una_since.val = x.t) ∧
      (c2.send.una.val < c2.send.max.val → c2.retrans.retransmissions.val = 0)) ∧
    (acksNew inc.agreed inc.proto x = false →
      c2.send.una = c.send.una ∧
      (probe = true → c2.retrans.una_since.val = x.t ∧ c2.retrans.retransmissions.val = 0) ∧
      (probe = false → c2.retrans.una_since = c.retrans.una_since ∧
        c2.retrans.retransmissions = c.retrans.retransmissions)) := by
  dsimp only
  constructor
  · intro newAck
    have advances := of_decide_eq_true (advanceLog.symm.trans newAck)
    have una' : c2.send.una = ack := by simpa only [advances, ↓reduceIte] using una
    have restarts (outstanding : c2.send.una.val < c2.send.max.val) :=
      stall.1 advances (by rwa [una', max] at outstanding)
    exact ⟨by rw [una']; exact advances, by rw [una']; exact bound,
      fun flight => (congrArg UScalar.val (restarts flight).1).trans time.symm,
      fun flight => by rw [(restarts flight).2]; rfl⟩
  · intro oldAck
    have stays := of_decide_eq_false (advanceLog.symm.trans oldAck)
    have probeLog : (x.seg.header.flags.ack && x.d.action == .process &&
        (zeroWindowRegime inc.agreed inc.proto ||
          zeroWindowRegime inc.agreed (inc.proto ++ [.received x]))) =
        decide (c.send.iss.val < c.send.una.val ∧
          (c.send.window = 0#u64 ∨ c2.send.window = 0#u64)) := by
      rw [ackFlag, processed]
      exact zeroWindowRegime_nonadvancing_go lwB lwE env hm synSent shift
        segment notSyn ackFlag processed oldAck m run
    refine ⟨by simpa only [stays, ↓reduceIte] using una, ?_, ?_⟩
    · intro zero
      obtain ⟨clock, count⟩ := (stall.2 stays).1 (of_decide_eq_true (probeLog.symm.trans zero))
      exact ⟨(congrArg UScalar.val clock).trans time.symm, by rw [count]; rfl⟩
    · intro nonzero
      exact (stall.2 stays).2 (of_decide_eq_false (probeLog.symm.trans nonzero))

#print axioms ackStall_matches_log

/-- `earliestOutstanding` against the record's new last log, after the accepted
ACK `go_snd_sync` reads: with SND.UNA and SND.MAX as they were (SEG.ACK =
SND.UNA), it is the old log's, and both are SND.UNA when SND.UNA ≠ SND.MAX
(as 32-bit sequence numbers) and none otherwise. Read from the `sndState`
fold through `go_snd_sync` (new log) and `RowMatchesInc.snd_sync` (old log). -/
theorem go_earliestOutstanding (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {x : Rx} {m : RecvMore}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state)
    (hsa : c.send.iss.val < c.send.una.val)
    (hshift : sndShiftNow inc.agreed inc.proto = c.agreed.send_shift.val)
    (hseg : SegRel sg arv.segment)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hxa : x.arrival = arv) (hact : x.d.action = .process)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hsend : c'.send = c2.send)
    (hft' : HasFourTuple c'.state)
    (hiss : c'.send.iss = c.send.iss)
    (huna : c'.send.una = c.send.una) (hmax : c'.send.max = c.send.max) :
    earliestOutstanding (procInc inc [.received x m]).agreed (procInc inc [.received x m]).proto =
      earliestOutstanding inc.agreed inc.proto ∧
    earliestOutstanding inc.agreed inc.proto =
      (if UInt32.ofNat c.send.una.val != UInt32.ofNat c.send.max.val then
        some (UInt32.ofNat c.send.una.val) else none) := by
  have hft : HasFourTuple c.state := TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple hest
  have hiss_max : c.send.iss.val < c.send.max.val := by have := env.una_le_max; omega
  have hiss' : c'.send.iss.val < c'.send.max.val := by rw [hiss, hmax]; exact hiss_max
  have hnew := go_snd_sync (m := m) lwB lwE env hm hest hsa hshift hseg hsyn hack hxa hact hgo hsend hft' hiss'
  dsimp only at hnew
  obtain ⟨n_iss, n_una, n_nxt, -⟩ := hnew
  obtain ⟨o_iss, o_una, o_nxt, -⟩ := hm.snd_sync hft hiss_max
  rw [huna] at n_una
  rw [hmax] at n_nxt
  unfold earliestOutstanding
  constructor <;>
    simp only [n_iss, n_una, n_nxt, o_iss, o_una, o_nxt, Option.isSome_some, Bool.true_and]

#print axioms go_earliestOutstanding

/-- SND.WND with SND.WL1 and SND.WL2 (`sndState`'s `wnd`) and the effective
send width after the accepted ACK `go_snd_sync` reads, when SEG.ACK = SND.UNA:
the step neither moves SND.UNA nor removes octets, so the window is the
segment's (SEG.SEQ, SEG.ACK, SEG.WND scaled by the row's send shift) exactly
when the segment is newer than the last update, "SND.WL1 < SEG.SEQ or
(SND.WL1 = SEG.SEQ and SND.WL2 =< SEG.ACK)" (RFC 9293 §3.10.7.4 fifth check),
with SND.WL1 and SND.WL2 the row's (`RowMatchesInc.snd_sync`), and the old
log's otherwise. `peerAckWindow` follows: on the old log it is SND.UNA with
the last window; on the new one the segment's scaled window when newer, and
the old log's otherwise. -/
theorem go_peerAckWindow (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {x : Rx} {m : RecvMore}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hest : c.state = .Established)
    (hsa : c.send.iss.val < c.send.una.val)
    (hshift : sndShiftNow inc.agreed inc.proto = c.agreed.send_shift.val)
    (hseg : SegRel sg arv.segment)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hxa : x.arrival = arv) (hact : x.d.action = .process)
    (hak : arv.segment.header.ack = UInt32.ofNat c.send.una.val) :
    let newer := lt32 (UInt32.ofNat c.send.wl1.val) arv.segment.header.seq ||
      (UInt32.ofNat c.send.wl1.val == arv.segment.header.seq &&
        le32 (UInt32.ofNat c.send.wl2.val) arv.segment.header.ack)
    let w := sg.window.val * 2 ^ c.agreed.send_shift.val
    let st := sndState (procInc inc [.received x m]).agreed (procInc inc [.received x m]).proto
    st.wnd = (if newer then some (arv.segment.header.seq, arv.segment.header.ack, w)
      else (sndState inc.agreed inc.proto).wnd) ∧
    (newer = true → st.effWnd = w) ∧
    (∃ w0, peerAckWindow inc.agreed inc.proto = some (UInt32.ofNat c.send.una.val, w0)) ∧
    peerAckWindow (procInc inc [.received x m]).agreed (procInc inc [.received x m]).proto =
      (if newer then some (UInt32.ofNat c.send.una.val, w)
        else peerAckWindow inc.agreed inc.proto) := by
  intro newer w st
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  have hiss_max : c.send.iss.val < c.send.max.val := by have := env.una_le_max; omega
  obtain ⟨hs_iss, hs_una, hs_nxt, hs_sa, -, hs_wnd, -⟩ := hm.snd_sync hft hiss_max
  have hcyc : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; rfl
  have hU : 4294967296 ≤ c.send.una.val := by
    have := env.iss_lo; have := env.iss_le_una; omega
  have hw32 : c.send.una.val % 4294967296 < 4294967296 := Nat.mod_lt _ (by decide)
  have hlU : lifted c.send.una.val (c.send.una.val % 4294967296) = c.send.una.val :=
    (TcpLayerAcceptable.at_next _ _ hU hw32).mpr rfl
  obtain ⟨hofA, -, hle32, hnxt32, -⟩ :=
    TcpLayerTopDataGeneralGoAckSeq.lifted_ack_cmp c.send.una.val c.send.max.val
      c.send.max_window.val (c.send.una.val % 4294967296) hU env.una_le_max (by have := env.flight_le; omega)
      env.max_window_le hw32 (by rw [hlU]; omega) (by rw [hlU]; exact env.una_le_max)
  rw [hlU] at hofA hle32
  have hofU : UInt32.ofNat (c.send.una.val % 4294967296) = UInt32.ofNat c.send.una.val := hofA.symm
  rw [hofU] at hle32 hnxt32
  have hxseg : x.seg = arv.segment := by show x.arrival.segment = _; rw [hxa]
  have hwnd_some : (sndState inc.agreed inc.proto).wnd.isSome = true :=
    TcpLayerTopTimersRtoRfc.sndState_wnd_isSome_of_synAcked _ _
      (by rw [hs_sa]; exact decide_eq_true hsa)
  obtain ⟨wl1₀, wl2₀, wnd₀, hw0⟩ : ∃ a b d, (sndState inc.agreed inc.proto).wnd = some (a, b, d) := by
    cases h : (sndState inc.agreed inc.proto).wnd with
    | none => rw [h] at hwnd_some; cases hwnd_some
    | some v => exact ⟨v.1, v.2.1, v.2.2, rfl⟩
  obtain ⟨hw1, hw2, -⟩ := hs_wnd (by rw [hest]; intro h; cases h) wl1₀ wl2₀ wnd₀ hw0
  have hst' : st = sndStep inc.agreed (sndState inc.agreed inc.proto) (inc.proto, .received x) := by
    show sndState _ (procInc inc (.received x m :: [])).proto = _
    rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc]
    exact (TcpLayerTopDataGeneralGoAckObs.observers_after inc.agreed inc.proto x _
      (TcpLayerTopDataGeneralGoAckObs.cwndOnly_proj (es := []) (by simp))).1
  have hpw : peerWindow x.seg (sndShiftNow inc.agreed inc.proto) = w := by
    unfold peerWindow
    have : x.seg.isSyn = false := by unfold Segment.isSyn; rw [hxseg]; simp [hsyn]
    have hw_lt : sg.window.val < 65536 := by have := sg.window.hBounds; simpa using this
    have hxwin : x.seg.header.window.toNat = sg.window.val := by
      rw [hxseg, hseg.window]
      simp only [UInt16.toNat_ofNat']
      have h2 : (2 : Nat) ^ 16 = 65536 := by decide
      rw [h2]
      exact Nat.mod_eq_of_lt hw_lt
    rw [this, hshift, hxwin]; rfl
  have hisSome : (sndState inc.agreed inc.proto).iss.isSome = true := by rw [hs_iss]; rfl
  have hsa_true : (sndState inc.agreed inc.proto).synAcked = true := by
    rw [hs_sa]; exact decide_eq_true hsa
  have hackx : x.seg.header.ack = UInt32.ofNat c.send.una.val := by rw [hxseg]; exact hak
  have hackfx : x.seg.header.flags.ack = true := by rw [hxseg]; exact hack
  have hnewer : (lt32 wl1₀ x.seg.header.seq || (wl1₀ == x.seg.header.seq &&
      le32 wl2₀ x.seg.header.ack)) = newer := by
    rw [hw1, hw2, hxseg]
  have hstep : st = { sndState inc.agreed inc.proto with
      una := (sndState inc.agreed inc.proto).una
      synAcked := true
      wnd := if newer then some (x.seg.header.seq, x.seg.header.ack, w)
        else (sndState inc.agreed inc.proto).wnd
      effWnd := if newer then w else (sndState inc.agreed inc.proto).effWnd
      maxWnd := max (sndState inc.agreed inc.proto).maxWnd w } := by
    rw [hst']
    unfold sndStep
    simp only [hact, hackfx, hisSome, beq_self_eq_true, Bool.and_self, ↓reduceIte, hpw]
    rw [hackx, hs_una, hs_nxt, TcpProtoSpec.SendStream.lt32_self, hle32, hnxt32, hsa_true, hw0]
    have hnewer' : (lt32 wl1₀ x.seg.header.seq || (wl1₀ == x.seg.header.seq &&
        le32 wl2₀ (UInt32.ofNat c.send.una.val))) = newer := by rw [← hackx]; exact hnewer
    simp only [hnewer', le_refl, decide_true, Bool.false_and, Bool.not_true, Bool.false_or,
      Bool.true_and, Bool.false_eq_true, ↓reduceIte, Bool.true_or, Bool.and_true]
  have hwnd' : st.wnd = (if newer then some (arv.segment.header.seq, arv.segment.header.ack, w)
      else (sndState inc.agreed inc.proto).wnd) := by
    rw [hstep, ← hxseg]
  have huna' : st.una = (sndState inc.agreed inc.proto).una := by rw [hstep]
  refine ⟨hwnd', fun hn => by rw [hstep, hn]; rfl, ⟨wnd₀, ?_⟩, ?_⟩
  · unfold peerAckWindow; rw [hw0, hs_una]; rfl
  · show st.wnd.map (fun v => (st.una, v.2.2)) = _
    rw [hwnd', huna', hs_una]
    cases newer
    · simp only [Bool.false_eq_true, ↓reduceIte]
      unfold peerAckWindow; rw [hs_una]
    · simp only [↓reduceIte, Option.map_some]

#print axioms go_peerAckWindow

/-- A zero window the new log's `peerAckWindow` names, after the accepted
ACK with SEG.ACK = SND.UNA (`go_peerAckWindow`): its SND.UNA is the row's,
and either the old log named the same zero window or the segment's window,
which the row `c'` holds as its send width (`go_snd_sync`), is zero. -/
theorem go_peerAckWindow_zero (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {x : Rx} {m : RecvMore}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hest : c.state = .Established)
    (hsa : c.send.iss.val < c.send.una.val)
    (hshift : sndShiftNow inc.agreed inc.proto = c.agreed.send_shift.val)
    (hseg : SegRel sg arv.segment)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hxa : x.arrival = arv) (hact : x.d.action = .process)
    (hak : arv.segment.header.ack = UInt32.ofNat c.send.una.val)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hsend : c'.send = c2.send)
    (hft' : HasFourTuple c'.state) (htw' : c'.state ≠ .TimeWait)
    (hiss : c'.send.iss = c.send.iss)
    (huna : c'.send.una = c.send.una) (hmax : c'.send.max = c.send.max) (b : UInt32)
    (hz : peerAckWindow (procInc inc [.received x m]).agreed (procInc inc [.received x m]).proto =
      some (b, 0)) :
    b = UInt32.ofNat c'.send.una.val ∧
      (peerAckWindow inc.agreed inc.proto = some (b, 0) ∨ c'.send.window.val = 0) := by
  obtain ⟨hwnd', heff, ⟨w0, hold⟩, hnew⟩ :=
    go_peerAckWindow (m := m) lwB lwE env hm hest hsa hshift hseg hsyn hack hxa hact hak
  have hiss_max : c.send.iss.val < c.send.max.val := by have := env.una_le_max; omega
  have hiss' : c'.send.iss.val < c'.send.max.val := by rw [hiss, hmax]; exact hiss_max
  have hsync := go_snd_sync (m := m) lwB lwE env hm (Or.inl hest) hsa hshift hseg hsyn hack hxa hact hgo
    hsend hft' hiss'
  dsimp only at hsync hwnd' heff hnew
  obtain ⟨-, -, -, -, -, hsw, -⟩ := hsync
  rw [hnew] at hz
  rw [huna]
  split at hz
  · rename_i hn
    simp only [Option.some.injEq, Prod.mk.injEq] at hz
    obtain ⟨rfl, hw⟩ := hz
    refine ⟨rfl, Or.inr ?_⟩
    rw [hn] at hwnd'
    simp only [↓reduceIte] at hwnd'
    obtain ⟨-, -, hsw3⟩ := hsw htw' _ _ _ hwnd'
    rw [← hsw3, heff hn, hw]
  · rw [hold] at hz
    simp only [Option.some.injEq, Prod.mk.injEq] at hz
    obtain ⟨rfl, rfl⟩ := hz
    exact ⟨rfl, Or.inl hold⟩

#print axioms go_peerAckWindow_zero

end TcpLayerTopDataGeneralGoAckSndRow
