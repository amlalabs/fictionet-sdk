import TcpLayerTopCloseArriveClosingGoRow
import TcpLayerTopCloseArriveClosingGoTailAny
import TcpLayerTopDataGeneralGoAdvRow

/-! # Match fields and log clauses of the processed CLOSING or LAST-ACK row (`TcpLayerTopCloseArriveClosingGoFields`)

RFC 9293 section 3.10.7.4, fifth check, CLOSING STATE: "In addition to the
processing for the ESTABLISHED state, if the ACK acknowledges our FIN, then
enter the TIME-WAIT state; otherwise, ignore the segment", and LAST-ACK
STATE. On a CLOSING or LAST-ACK row whose ACK check answered `Go` with the
row `c2`, the processed row `c'` is `c2` but for the fields the receive tail
sets (`TcpLayerTopCloseArriveClosingGoTail.close_tail_keep`); the send side is
`c2`'s. The record's new last log is `procInc inc (.received x m :: es)`,
with `es` the reaction entries (`ReactEntry`).

* `go_snd_sync_open`: `TcpLayerTopDataGeneralGoAckSndRow.go_snd_sync` with its
  ESTABLISHED premise replaced by what the proof reads: the row has a
  four-tuple and is not in TIME-WAIT.
* `close_go_snd_sync`: `RowMatchesInc.snd_sync` of `c'` against the new last
  log, for a row whose SYN is acknowledged (ISS < SND.UNA).
* `una_lt_max_of_earliest`: a row whose `snd_sync` holds has SND.UNA <
  SND.MAX whenever the log has an earliest outstanding octet; with
  `close_go_snd_sync` this is `close_go_unacked_una_lt`, the SND.UNA < SND.MAX
  half of `ProcRowOk.unacked_rto_armed`.
* `gen_mono_proc`: `ProcRowOk.gen_mono` of a row whose generation is the old
  row's, after the arrival's host event and its reaction's, all of the old
  row's record; `close_go_gen_mono` for `c'`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralGoLog TcpLayerTopDataGeneralGoAckSnd
open TcpLayerTopDataGeneralProcEvs
open TcpLayerTopDataGeneralGoAckObs (ReactEntry)
open TcpLayerTopFrame (Fld)
open TcpLayerAcceptable (lifted)

set_option autoImplicit false

namespace TcpLayerTopCloseArriveClosingGoFields

section Snd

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
answered `Go` (row `c2`), with `c'`'s send fields those of `c2`, on an open
row with a four-tuple, not in TIME-WAIT, whose SYN is acknowledged, or whose
SND.UNA the ACK leaves where it was, with IRS kept (`hsa`; `go_snd_sync`
reads no more of the state). -/
theorem go_snd_sync_open (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {x : Rx} {m : RecvMore}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hft : HasFourTuple c.state) (htw : c.state ≠ .TimeWait)
    (hsa : c.send.iss.val < c.send.una.val ∨
      (c'.send.una = c.send.una ∧ c'.recv.irs = c.recv.irs))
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
    (c'.state ≠ .TimeWait → (peerSyn (procInc inc [.received x m]).proto).isSome = true →
      st.wnd = none → c'.send.wl1 = c'.recv.irs ∧ c'.send.wl2 = c'.send.iss ∧
        ∀ ps, peerSyn (procInc inc [.received x m]).proto = some ps →
          ps.seg.header.seq = UInt32.ofNat c'.recv.irs.val) := by
  intro _ hlt'
  have hlim : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide
  have hU : 4294967296 ≤ c.send.una.val := by
    have := env.iss_lo; have := env.iss_le_una
    have hcyc : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; rfl
    omega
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
  have haw : sg.ack.val < 4294967296 := by have := sg.ack.hBounds; simpa using this
  have hackv : ack.val = lifted c.send.una.val sg.ack.val := by
    obtain ⟨ack', hack'', hackv⟩ := TcpLayerAcceptable.ok_of_spec
      (TcpLayerAcceptable.lift_seq_spec c.send.una sg.ack hU2)
    rw [hlift] at hack''
    obtain rfl := TcpLayerArrive.ok_inj hack''
    exact hackv
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hr
    have hoor : ack.val < c.send.una.val - c.send.max_window.val ∨ c.send.max.val < ack.val := by
      omega
    exact absurd (hout hoor).1 (by intro h; cases h)
  obtain ⟨-, -, -, -, -, -, -, -, -, h2iss, h2una, h2max, -, h2mw, -, -⟩ := hin2 hrange
  obtain ⟨hupd0, hbelow, -, -⟩ := hwinp hrange
  -- Our SYN is acknowledged, or SND.UNA stays: the ACK is not above it.
  have hnadv : c.send.iss.val < c.send.una.val ∨ ¬ c.send.una.val < ack.val := by
    rcases hsa with hsa | ⟨hstay, -⟩
    · exact Or.inl hsa
    · refine Or.inr fun hlt => ?_
      have hu : c'.send.una.val = (if c.send.una.val < ack.val then ack else c.send.una).val := by
        rw [hsend, h2una]
      rw [hstay, ite_eq_left hlt] at hu
      omega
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
      rintro ⟨same, hlt⟩
      rcases hnadv with hsa | hstay
      · exact Nat.lt_irrefl _ (same ▸ hsa)
      · exact hstay hlt
    exact ⟨fun h => hT (Or.inr h), hF noSynAck⟩
  have hfacts := take_window_go_facts (wv := sg.window.val) hpos32 hack32 hin hbelow
  dsimp only at hfacts
  obtain ⟨hupd, hkeep⟩ := hfacts
  have hiss_max : c.send.iss.val < c.send.max.val := by
    have h := hlt'
    rw [hsend, h2iss, h2max] at h
    exact h
  have hw_lt : sg.window.val < 65536 := by have := sg.window.hBounds; simpa using this
  have hxwin : x.seg.header.window.toNat = sg.window.val := by
    rw [hxseg, hseg.window]
    simp only [UInt16.toNat_ofNat']
    have h2 : (2 : Nat) ^ 16 = 65536 := by decide
    rw [h2]
    exact Nat.mod_eq_of_lt hw_lt
  have hsa2 : c.send.iss.val < c.send.una.val ∨
      ¬ c.send.una.val < lifted c.send.una.val sg.ack.val := by
    rw [← hackv]; exact hnadv
  rw [hackv] at hupd hkeep hrange
  obtain ⟨iss, una, nxt, acked, maxWnd, window, last⟩ :=
    snd_sync_go (es := []) (aw := sg.ack.val) (wv := sg.window.val) hm hft
      htw (by simp) hiss_max hsa2 hU env.una_le_max env.flight_le
      env.max_window_le hshift env.peer_syn hact (by rw [hxseg]; exact hack)
      (by rw [hxseg]; exact hsyn) (by rw [hxseg]; exact hseg.ack) haw hxwin hrange.1 hrange.2
      (by rw [hsend]; exact h2iss) (by rw [hsend]; exact h2max)
      (by rw [hsend, h2una, ← hackv]; by_cases h : c.send.una.val < ack.val <;> simp [h])
      (by rw [hsend]; exact h2mw)
      (fun h1 h2 => by rw [hsend]; exact hupd h1 h2)
      (fun h => by rw [hsend]; exact hkeep h)
  refine ⟨iss, una, nxt, acked, maxWnd, fun _ => window, fun _ _ hw => ?_⟩
  rcases hsa with hsa | ⟨-, hirs⟩
  · -- our SYN acknowledged: the log has its window, before the ACK and after it
    have hwnd_some : (sndState inc.agreed inc.proto).wnd.isSome = true := by
      obtain ⟨-, -, -, hsa', -⟩ := hm.snd_sync hft hiss_max
      exact TcpLayerTopTimersRtoRfc.sndState_wnd_isSome_of_synAcked _ _
        (by rw [hsa']; exact decide_eq_true hsa)
    exact wnd_none_clause (P := True) (Q := True)
      (wnd_isSome_procInc (es := []) (fun _ h => by cases h) hwnd_some) trivial trivial hw
  · obtain ⟨e1, e2, e3⟩ := last hw
    have hxsyn : x.seg.isSyn = false := by
      unfold Segment.isSyn; rw [hxseg]; simp [hsyn]
    have hpsx : peerSyn (procInc inc [.received x m]).proto = peerSyn inc.proto := by
      rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc]
      simp only [proj, List.filterMap_nil, List.append_nil]
      exact TcpLayerTopInv.peerSyn_snoc_rx_keep _ _ (Or.inl hxsyn)
    refine ⟨e1.trans hirs.symm, e2, fun ps h => ?_⟩
    rw [hirs]
    exact e3 ps (hpsx ▸ h)

#print axioms go_snd_sync_open

/-- The send side of the processed CLOSING or LAST-ACK row, for any segment the
ACK check takes (acceptable, or outside the window with the zero-window
allowance, with or without a FIN): `c'`'s send fields are `c2`'s, and SND.UNA
is `c2`'s SND.UNA, at most SND.MAX, with ISS and SND.MAX kept. -/
theorem close_go_send_any (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c' : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : OpenEnv lwB lwE c a p rs)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck) (hrfin : c.recv.fin = true)
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {s : Segment} {reply : arrive.Reply} (hseg : SegRel sg s)
    (hrst : s.header.flags.rst = false) (hsyn : s.header.flags.syn = false)
    (hack : s.header.flags.ack = true)
    (hverd : rxVerd c s = .accept ∨
      (rxVerd c s = .outsideWindow ∧ rxRcvWnd c = 0 ∧
        ((s.header.seq = rxRcvNxt c ∧ (s.header.flags.ack = true ∨ s.header.flags.urg = true)) ∨
         (s.header.seq = rxRcvNxt c + 1 ∧ s.header.flags.ack = true))))
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c')) :
    c'.send = c2.send ∧ c'.state = c2.state ∧ c'.generation = c.generation ∧
    c'.send.iss = c.send.iss ∧ c'.send.max = c.send.max ∧
    c.send.una.val ≤ c'.send.una.val ∧ c'.send.una.val ≤ c'.send.max.val := by
  obtain ⟨-, -, k_st, -, -, -, -, -, k_send, -, -, -, -, -, -, -, -, hshape, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any lwB lwE env hst hrfin
      hseg hrst hsyn hack hverd hgo hrun
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', -, hout, hin2⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec _ _ _ _
      lwB lwE c sg sack sack_len env.state env.cold env.send_buf env.sacked
      env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst hs1 hs2
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hn
    have h1 := (hout (by omega)).1
    cases h1
  obtain ⟨-, -, -, -, -, -, -, -, -, hiss2, huna2, hmax2, -⟩ := hin2 hrange
  have hgen2 : c2.generation = c.generation := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hg, -⟩ := hin2 hrange
    exact hg
  have hsend : c'.send = c2.send := k_send
  have hgen : c'.generation = c2.generation := by rw [hshape]
  have hu : c'.send.una.val = (if c.send.una.val < ack.val then ack else c.send.una).val := by
    rw [hsend, huna2]
  have hle := env.una_le_max
  refine ⟨hsend, k_st, hgen.trans hgen2, by rw [hsend, hiss2], by rw [hsend, hmax2], ?_, ?_⟩
  · rw [hu]; split <;> omega
  · rw [hu, hsend, hmax2]; split <;> omega

#print axioms close_go_send_any

/-- The send side of the processed CLOSING or LAST-ACK row (`close_go_send_any`
for an acceptable segment). -/
theorem close_go_send (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c' : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : OpenEnv lwB lwE c a p rs)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck) (hrfin : c.recv.fin = true)
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {s : Segment} {reply : arrive.Reply} (hseg : SegRel sg s)
    (hrst : s.header.flags.rst = false) (hsyn : s.header.flags.syn = false)
    (hack : s.header.flags.ack = true)
    (hverd : rxVerd c s = .accept)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (_hnotw : s.header.flags.fin = false ∨ c2.state ≠ .TimeWait) :
    c'.send = c2.send ∧ c'.state = c2.state ∧ c'.generation = c.generation ∧
    c'.send.iss = c.send.iss ∧ c'.send.max = c.send.max ∧
    c.send.una.val ≤ c'.send.una.val ∧ c'.send.una.val ≤ c'.send.max.val :=
  close_go_send_any lwB lwE env hst hrfin hseg hrst hsyn hack (Or.inl hverd) hgo hrun

#print axioms close_go_send

/-- **`snd_sync` of the processed CLOSING or LAST-ACK row** against the
record's new last log (the arrival and its reaction), for a row whose SYN is
acknowledged or whose SND.UNA the ACK leaves where it was (with no send window
yet, the log's update test reads SND.WL1 = IRS and SND.WL2 = ISS as the row
does: `snd_sync_go`). -/
theorem close_go_snd_sync (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck) (hrfin : c.recv.fin = true)
    (hsa : c.send.iss.val < c.send.una.val ∨ c'.send.una = c.send.una)
    (hshift : sndShiftNow inc.agreed inc.proto = c.agreed.send_shift.val)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment = .accept ∨
      (rxVerd c arv.segment = .outsideWindow ∧ rxRcvWnd c = 0 ∧
        ((arv.segment.header.seq = rxRcvNxt c ∧
            (arv.segment.header.flags.ack = true ∨ arv.segment.header.flags.urg = true)) ∨
         (arv.segment.header.seq = rxRcvNxt c + 1 ∧ arv.segment.header.flags.ack = true))))
    (hxa : x.arrival = arv) (hact : x.d.action = .process)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hes : ∀ e ∈ es, ReactEntry e) :
    Fld.snd_sync.holds lwB lwE l' nm' c' (procInc inc (Entry.received x m :: es)) := by
  have hft : HasFourTuple c.state := by rcases hst with h | h | h <;> rw [h] <;> trivial
  have htw : c.state ≠ .TimeWait := by rcases hst with h | h | h <;> rw [h] <;> intro h' <;> cases h'
  obtain ⟨hsend, -⟩ := close_go_send_any lwB lwE env hst hrfin hseg hrst hsyn hack hverd hgo hrun
  -- the receive tail of a row that took the peer's FIN keeps IRS
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hrecv, hshape, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any lwB lwE env hst hrfin
      hseg hrst hsyn hack hverd hgo hrun
  have hirs : c'.recv.irs = c.recv.irs :=
    (congrArg (fun r : conn.Conn B E => r.incarnation.recv.irs) hshape).trans
      (congrArg (fun r => r.irs) hrecv)
  dsimp only [Fld.holds]
  intro hft' hlt
  have h := go_snd_sync_open (m := m) (x := x) lwB lwE env hm hft htw
    (hsa.imp id (fun h => ⟨h, hirs⟩)) hshift hseg hsyn hack hxa
    hact hgo hsend hft' hlt
  rw [TcpLayerTopDataGeneralGoAdvRow.sndState_react inc x m es hes,
    TcpLayerTopDataGeneralGoAdvRow.peerSyn_react inc x m es hes]
  exact h

#print axioms close_go_snd_sync

end Snd

section Log

variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-- A row whose `snd_sync` holds, with a four-tuple and SND.UNA ≤ SND.MAX
within 2^32, has SND.UNA < SND.MAX whenever its log has an earliest
outstanding octet: `earliestOutstanding` is SND.UNA exactly when SND.UNA and
SND.NXT differ as 32-bit numbers. -/
theorem una_lt_max_of_earliest {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hsnd : Fld.snd_sync.holds lwB lwE l nm row inc) (hft : HasFourTuple row.state)
    (hiss : row.send.iss.val < row.send.max.val) (hle : row.send.una.val ≤ row.send.max.val)
    {t0 : UInt32} (ht0 : earliestOutstanding inc.agreed inc.proto = some t0) :
    row.send.una.val < row.send.max.val := by
  obtain ⟨-, hu, hn, -⟩ := hsnd hft hiss
  by_contra hge
  have heq : row.send.una.val = row.send.max.val := by omega
  unfold earliestOutstanding at ht0
  simp [hu, hn, heq] at ht0

#print axioms una_lt_max_of_earliest

/-- `ProcRowOk.gen_mono` after an arrival on slot `at_`: the call log grows by
the arrival's host event and its reaction's, all of the old row's record, and
the row keeps its generation. -/
theorem gen_mono_proc {l rest : List (CallsEv Msg)} {at_ : Usize} {c c' : conn.Conn Bf Rn}
    {p : Lookup.Pair Address} {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (hold : ∀ g, tcpNameId { row := at_, generation := g } ∈ names (toHostLog l) →
      g.val ≤ c.generation.val)
    (hgen : c'.generation = c.generation)
    (hrest : toHostLog rest =
      es.map fun e => HostEv.conn (slotRecordId at_ c) (TcpLayerTopDataGeneralGoReads.reactTag e)) :
    ∀ g, tcpNameId { row := at_, generation := g } ∈
        names (toHostLog (l ++ procEv (slotRecordId at_ c) p x m :: rest)) →
      g.val ≤ c'.generation.val := by
  intro g hg
  rw [hgen]
  rw [toHostLog_append, TcpLayerTopRecoverable.names_append, List.mem_append] at hg
  rcases hg with hg | hg
  · exact hold g hg
  · have heq : tcpNameId { row := at_, generation := g } = slotRecordId at_ c := by
      simp only [toHostLog, procEv, names, List.mem_cons] at hg
      rcases hg with hg | hg
      · exact hg
      · rw [hrest] at hg
        exact TcpLayerTopDataGeneralGoAdvRow.names_react _ es _ hg
    have hg' := congrArg fictionet_interface_streams.tcp.TcpName.generation (tcpNameId_inj heq)
    simp only at hg'
    rw [hg']

#print axioms gen_mono_proc

/-- `ProcRowOk.pending_report_pullable` of any row after the arrival and its
reaction, when no endpoint obligation is pending after them (the second
conclusion of `TcpLayerTopDataGeneralGoAdvReact.go_slice_reads_open`). -/
theorem pending_report_pullable_of_clear {inc : Inc Msg} {x : Rx} {m : RecvMore}
    {es : List (Entry Msg)} {P : Prop}
    (clear : NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log ++ Entry.received x m :: es) inc.start.isReopened) :
    ¬ NoPendingEndpointObligations tcpEndpointConfig
        (procInc inc (Entry.received x m :: es)).agreed
        (entries (procInc inc (Entry.received x m :: es)).log)
        (procInc inc (Entry.received x m :: es)).start.isReopened → P := by
  intro h
  rw [procInc_entries] at h
  exact (h clear).elim

#print axioms pending_report_pullable_of_clear

end Log

section Unacked

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- **The SND.UNA < SND.MAX half of `ProcRowOk.unacked_rto_armed`** for the
processed CLOSING or LAST-ACK row: an earliest outstanding octet in the new
last log means SND.UNA < SND.MAX (`close_go_snd_sync`,
`una_lt_max_of_earliest`). After the ACK of our FIN (CLOSING -> TIME-WAIT)
SND.UNA is SND.MAX and the log has none. -/
theorem close_go_unacked_una_lt (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hst : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck) (hrfin : c.recv.fin = true)
    (hsa : c.send.iss.val < c.send.una.val)
    (hshift : sndShiftNow inc.agreed inc.proto = c.agreed.send_shift.val)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment = .accept ∨
      (rxVerd c arv.segment = .outsideWindow ∧ rxRcvWnd c = 0 ∧
        ((arv.segment.header.seq = rxRcvNxt c ∧
            (arv.segment.header.flags.ack = true ∨ arv.segment.header.flags.urg = true)) ∨
         (arv.segment.header.seq = rxRcvNxt c + 1 ∧ arv.segment.header.flags.ack = true))))
    (hxa : x.arrival = arv) (hact : x.d.action = .process)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hes : ∀ e ∈ es, ReactEntry e) :
    ∀ t0, earliestOutstanding (procInc inc (Entry.received x m :: es)).agreed
        (procInc inc (Entry.received x m :: es)).proto = some t0 →
      c'.send.una.val < c'.send.max.val := by
  intro t0 ht0
  have hsnd := close_go_snd_sync (l' := l) (nm' := nm) (m := m) lwB lwE env hm hst hrfin
    (Or.inl hsa) hshift
    hseg hrst hsyn hack hverd hxa hact hgo hrun hes
  obtain ⟨-, hst2, -⟩ := TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any lwB lwE env hst hrfin
    hseg hrst hsyn hack hverd hgo hrun
  obtain ⟨-, hstate, -, hiss, hmax, -, hle⟩ :=
    close_go_send_any lwB lwE env hst hrfin hseg hrst hsyn hack hverd hgo hrun
  have hft' : HasFourTuple c'.state := by
    rw [hstate]; rcases hst2 with h | h | h | h <;> rw [h] <;> trivial
  have hiss' : c'.send.iss.val < c'.send.max.val := by
    rw [hiss, hmax]; have := env.una_le_max; omega
  exact una_lt_max_of_earliest hsnd hft' hiss' hle ht0

#print axioms close_go_unacked_una_lt

end Unacked

end TcpLayerTopCloseArriveClosingGoFields
