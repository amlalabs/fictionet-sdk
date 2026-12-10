import TcpLayer.Lemmas.Handshake.Cookie.Records.Karn
import TcpLayer.Lemmas.Handshake.Cookie.Final.Facts
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Match.SynRecvGoProcRowOk

/-!
# Without an RTT sample the final row fails Karn's clause

RFC 6298 section 3 with RFC 4987 section 3.6 (rfc/tcp/DEVIATIONS.md entry 5):
the seated step logs no RTT sample for the acknowledged rebuilt <SYN,ACK>
(`TcpLayerCookieFinal.seated_rtt_none`; its reactions are an urgent report
and a congestion record, `TcpLayerCookieHost2.cookieEs`), and the final row's
Karn marker is off (the seated row's is, `Run.karnOff`, and the go path sets
none, `synRecv_go_tail_rows`). `RowRecovery.karn_unsampled` (`KarnUnsampled`)
asks the marker on for a once-sent stream send with no sample, loss, timeout
or retransmission after it, which the rebuilt <SYN,ACK> is.

`seated_final_not_karnUnsampled`: with no RTT sample and no loss among the
reactions, the final row does not meet `KarnUnsampled` against the opened
log. So the `RowRecords` premise of `seated_recordsStep` holds for the real
step only through `npo` (`SeatNoPending` as typed today, which asks the
sample); once `SeatNoPending` is restated at the record's cookie flag,
`KarnUnsampled` needs the same flag (the rebuilt <SYN,ACK> exempt, as in
`PendingRttSamplesOkWith`).

Native check (probe/opus-pl-p5e3, `cookie_seat_fact.rs`, 210,698 seated
confirmations): Karn off and no RTT estimate on every final row.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerCookieSeatedPremises TcpLayerCookieShape
open TcpLayerTopDataGeneralGoAckObs (ReactEntry)

set_option autoImplicit false

namespace TcpLayerCookieRecords

variable {M Bf Rn Rw Ow : Type}
variable {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : memory.Config}
  {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {s0 : Tcp M Bf Rn Rw Ow}
  {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
  {at_ : Usize} {row : conn.Conn Bf Rn} {eff : U64} {sg : arrive.Seg} {ends : conn.Ends}
  {peerMss : U16} {accepted : conn.Conn Bf Rn} {free : U64} {seatedRow c' : conn.Conn Bf Rn}
  {sent : U64} {nm : Nat} {inc : Inc Msg} {net : Network} {tag : Cookie.Tag} {localMss : Nat}
  {p : Pair Address} {a : Agreed} {r : Rx} {rm : RecvMore} {s : Tx} {sm : SendMore} {y : Rx}
  {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
  {ce : Bool} {reply : arrive.Reply}

/-- **Without an RTT sample the final row fails Karn's clause** (see the
module comment). -/
theorem seated_final_not_karnUnsampled
    (run : Run mem laws config key cookieKey s0 cs l at_ row eff sg ends peerMss accepted
      (TcpEffect.cookieAckOwed accepted free) seatedRow sent)
    (op : Opening laws config key l nm row inc eff sg ends peerMss net tag localMss p a r rm s sm y)
    (bits : TcpEffect.confirmBits sg.flags = arrive.ACK)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst (TcpEffect.cookieSynAckSent seatedRow sent) sg
      bytes sack sackLen ce = ok (reply, c'))
    {ym : RecvMore} {es : List (Entry Msg)} (hes : ∀ e ∈ es, ReactEntry e)
    (noRtt : ∀ e ∈ es, ∀ t rt, e ≠ .rtt t rt)
    (noLoss : ∀ e ∈ es, ∀ t z, e ≠ .lossDetected t z) :
    ¬ TcpLayerTopRowRecovery.KarnUnsampled c' (openInc inc p a r rm s sm y ym es) := by
  intro karn
  obtain ⟨c2, g⟩ := seated_go run op bits hbytes hrun
  have k := g.keep
  have four' : HasFourTuple c'.state := by
    rcases k.live_state with e | e | e | e | e <;> rw [e] <;> trivial
  have stampsOff : (TcpEffect.cookieSynAckSent seatedRow sent).agreed.stamps = .Off := by
    obtain ⟨start, -, -, hc⟩ := run.closed
    rw [hc]
    exact run.acceptedFacts.stamps
  have stamps' : c'.agreed.stamps = .Off := by rw [k.agreed]; exact stampsOff
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, hkarn, -⟩ :=
    TcpLayerTopHandshakeSynRecvGoMatch.synRecv_go_tail_rows g.state g.wf g.recv.hlo g.recv.hwnd
      g.recv.hruns g.recv.hroom g.recv.hnot op.ackSeg g.rst g.syn g.ack (fun _ => g.recv.hfin0)
      g.goVerdict g.recv.hrfin g.recv.hnoKept hbytes g.go hrun
  have karnOff : c'.karn.active = false := by
    cases h : c'.karn.active
    · rfl
    · have := (hkarn h).1
      rw [run.karnOff] at this
      cases this
  have clean := op.listenClean
  have sh := op.shape
  set tr0 := entries inc.log with htr0
  have hT : entries (openInc inc p a r rm s sm y ym es).log =
      (tr0 ++ [.received r rm, .sent s sm, .received y ym]) ++ es := by
    rw [openInc_entries, ← htr0]; simp
  set T := entries (openInc inc p a r rm s sm y ym es).log with hTdef
  have hTi : T[tr0.length + 1]? = some (.sent s sm) := by
    rw [hT, List.getElem?_append_left (by simp)]
    exact TcpLayerCookieTrace.get3_b _ _ _ _
  have takeI : T.take (tr0.length + 1) = tr0 ++ [.received r rm] := by
    rw [hT, List.take_append_of_le_length
      (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)]
    exact TcpLayerCookieTrace.take3_b _ _ _ _
  have hstream : streamSend a (proj (T.take (tr0.length + 1))) s.seg = true := by
    rw [takeI, TcpLayerCookieTrace.proj_listen_append clean,
      show proj [Entry.received r rm] = [Event.received r] from rfl]
    simp [streamSend, TcpLayerCookieTrace.sndState_r, TcpLayerCookieTrace.s_rst sh,
      TcpLayerCookieTrace.keepAliveForm_init]
  have once : sentOnce a T (tr0.length + 1) s := by
    intro j _ hne z m hz
    rw [hT] at hz
    exact absurd (sent_index clean hes hz).1 hne
  have hlen1 : 0 < s.seg.segLen := by
    simp [Segment.segLen, sh.s_data, sh.s_flags, Cookie.synAckOnly]
  have notEv : ¬ TcpLayerTopRowRecovery.KarnEv a T (tr0.length + 1) := by
    have after : ∀ k e, tr0.length + 1 < k → T[k]? = some e →
        e = .received y ym ∨ e ∈ es := by
      intro k e hk he
      rw [hT] at he
      by_cases hk3 : k < tr0.length + 3
      · rw [List.getElem?_append_left (by simpa using hk3)] at he
        rcases TcpLayerCookieTrace.get3 he with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, he'⟩
        · omega
        · omega
        · omega
        · exact Or.inl he'
      · rw [List.getElem?_append_right (by simp; omega)] at he
        exact Or.inr (List.mem_of_getElem? he)
    rintro (⟨k, t, rt, hk, -, hkv⟩ | ⟨k, e, hk, -, hkv, hm⟩)
    · rcases after k _ hk hkv with he | he
      · cases he
      · exact noRtt _ he t rt rfl
    · rcases after k e hk hkv with rfl | he
      · exact hm
      · rcases hes e he with ⟨t, rt, rfl⟩ | ⟨t, n, rfl⟩ | ⟨t, cv, rfl⟩ | ⟨t, rfl⟩ | ⟨t, z, rfl⟩
        · exact noRtt _ he t rt rfl
        · exact hm
        · exact hm
        · exact hm
        · exact noLoss _ he t z rfl
  have := (karn four' stamps' (tr0.length + 1) s sm hTi hstream once hlen1 notEv).1
  rw [karnOff] at this
  cases this

#print axioms seated_final_not_karnUnsampled

end TcpLayerCookieRecords
