import TcpLayer.Effect.Cookie.OpenCookieListener
import TcpLayer.Effect.User.SeatIss
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Row.Wf

/-!
# The run that seats a cookie confirmation, as the go lemmas read it

RFC 4987 §3.6: a record in LISTEN takes a confirming <ACK> by rebuilding the
TCB the cookie stood for. `open_cookie_listener` does it on the row the
segment was found for (`TcpEffect.OpenCookieListenerRun.seated`): the row,
with its clock at the call's time (`{ row with now := eff }`, what
`tick_row_for_take` leaves on a row in LISTEN), accepts the rebuilt <SYN>
(`accept_syn_with_mtu` on `rebuiltSynSeg`, standalone MSS), puts its window
edge at RCV.NXT and its ACK owed (`cookieAnnounced`), seats ISS at
SEG.ACK-1 (`seat_iss`) and marks the <SYN,ACK> sent (`cookieSynAckSent`).

* `Run`: the facts of one such run on a host whose invariant (`RowsInv`,
  `NotBeforeInv`) holds, with the row in LISTEN in its slot.
* `seatRow`: the seated row in closed form, the accepted row with only the
  fields the seat changes.
* `Run.closed`: the seated row is `seatRow` at `start` = SEG.ACK-1 (lifted
  by one cycle) and `sent` = `start` + 1.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerCookieSeatedPremises

variable {M Bf Rn Rw Ow : Type}

/-- The seated row in closed form: the accepted row with its window edge at
RCV.NXT, its ACK owed as `ackOwed`, every send sequence variable and the
recovery point at `start` (`seat_iss`), then SND.NXT and SND.MAX at `sent`. -/
def seatRow (accepted : conn.Conn Bf Rn) (ackOwed : Bool) (start sent : U64) : conn.Conn Bf Rn :=
  TcpEffect.cookieSynAckSent (TcpEffect.seated (TcpEffect.cookieAnnounced accepted ackOwed) start) sent

/-- A run of `open_cookie_listener` that seats the confirmation `sg` on the
row `row` in LISTEN at slot `at_` of the host `s`, read as the go lemmas need
it: the host's row invariant, the accepted row, the seat and the <SYN,ACK>
marked sent. -/
structure Run (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32)
    (s : Tcp M Bf Rn Rw Ow) (cs : Nat → List (TcpProtoSpec.HostForm.Inc Msg))
    (l : List (TcpProtoSpec.HostCalls.CallsEv Msg)) (at_ : Usize) (row : conn.Conn Bf Rn) (eff : U64)
    (sg : arrive.Seg) (ends : conn.Ends) (peerMss : U16) (accepted : conn.Conn Bf Rn)
    (ackOwed : Bool) (seatedRow : conn.Conn Bf Rn) (sent : U64) : Prop where
  rows : RowsInv mem laws config key cookieKey deviceMtu s cs l
  notBefore : NotBeforeInv deviceMtu mem laws s cs l
  slot : SlotSome mem s at_ row
  listening : row.state = .Listen
  accept : user.Conn.accept_syn_with_mtu mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } (some peerMss) none
    fictionet_proto_tcp.segment.Permitted.No (TcpEffect.rebuiltSynSeg sg) ends eff 0#u32 = ok accepted
  seatIss : user.Conn.seat_iss mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst
    (TcpEffect.cookieAnnounced accepted ackOwed) (core.num.U32.wrapping_sub sg.ack 1#u32) = ok seatedRow
  synAckEnd : seatedRow.incarnation.send.iss + 1#u64 = ok sent

section
variable {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : memory.Config}
  {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32} {s : Tcp M Bf Rn Rw Ow}
  {cs : Nat → List (TcpProtoSpec.HostForm.Inc Msg)} {l : List (TcpProtoSpec.HostCalls.CallsEv Msg)}
  {at_ : Usize} {row : conn.Conn Bf Rn} {eff : U64} {sg : arrive.Seg} {ends : conn.Ends}
  {peerMss : U16} {accepted : conn.Conn Bf Rn} {ackOwed : Bool} {seatedRow : conn.Conn Bf Rn}
  {sent : U64}

/-- The accept step of the run, as `accept_syn` (standalone MSS). -/
theorem Run.acceptSyn
    (run : Run mem laws config key cookieKey deviceMtu s cs l at_ row eff sg ends peerMss accepted ackOwed
      seatedRow sent) :
    user.Conn.accept_syn mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } (some peerMss) none
      fictionet_proto_tcp.segment.Permitted.No (TcpEffect.rebuiltSynSeg sg) ends eff = ok accepted := by
  unfold user.Conn.accept_syn
  exact run.accept

/-- The accepted row's facts the ordinary listener SYN receipt installs. -/
theorem Run.rowFacts
    (run : Run mem laws config key cookieKey deviceMtu s cs l at_ row eff sg ends peerMss accepted ackOwed
      seatedRow sent) :
    TcpLayerTopHandshakeArriveListenSyn.AcceptedSynRowFacts laws config row accepted ends eff :=
  TcpLayerTopHandshakeArriveListenSyn.accept_syn_row_wf (cookieKey := cookieKey) (deviceMtu := deviceMtu) run.rows
    run.notBefore run.slot run.listening run.acceptSyn

/-- The seated row in closed form: ISS at SEG.ACK-1 lifted by one cycle and
the <SYN,ACK> sent, SND.NXT = SND.MAX = ISS + 1. -/
theorem Run.closed
    (run : Run mem laws config key cookieKey deviceMtu s cs l at_ row eff sg ends peerMss accepted ackOwed
      seatedRow sent) :
    ∃ start : U64,
      start.val = seq.CYCLE.val + (sg.ack.val + 4294967296 - 1) % 4294967296 ∧
      sent.val = start.val + 1 ∧
      TcpEffect.cookieSynAckSent seatedRow sent = seatRow accepted ackOwed start sent := by
  have u32Size : UScalar.size UScalarTy.U32 = 4294967296 := by
    rw [UScalar.size_def, UScalarTy.U32_numBits_eq]; rfl
  have quietUrgent :
      (TcpEffect.cookieAnnounced accepted ackOwed).incarnation.send_cold.urgent_active = false := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, urgAct, _⟩ :=
      TcpLayerTopHandshakeListenSynTrace.accept_syn_full_spec _ _ _ _ (bufLaw laws) _ _ _ _ _ _ _ _
        run.listening run.acceptSyn
    exact urgAct
  cases (TcpEffect.seat_iss_effect _ _ _ _ _ _ _).mp run.seatIss with
  | urgent _ urgentActive _ => rw [quietUrgent] at urgentActive; cases urgentActive
  | @quiet start add _ =>
    have hcyc : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
    have hstart : start.val = seq.CYCLE.val + (sg.ack.val + 4294967296 - 1) % 4294967296 := by
      have hy := TcpLayerTopHandshakeConnOps.fromU64U32_val (core.num.U32.wrapping_sub sg.ack 1#u32)
      obtain ⟨r, hr, hrv⟩ := TcpLayerAcceptable.ok_of_spec
        (UScalar.add_spec (x := seq.CYCLE) (y := core.convert.num.FromU64U32.from
          (core.num.U32.wrapping_sub sg.ack 1#u32)) (by scalar_tac))
      obtain rfl := Library.ok_inj (add.symm.trans hr)
      rw [hrv, hy, core.num.U32.wrapping_sub_val_eq, u32Size]
      have one : (1#u32 : U32).val = 1 := by simp
      omega
    have hsent : sent.val = start.val + 1 := by
      obtain ⟨r2, hr2, hr2v⟩ := TcpLayerAcceptable.ok_of_spec
        (UScalar.add_spec (x := start) (y := 1#u64) (by scalar_tac))
      have same : sent = r2 := Library.ok_inj (run.synAckEnd.symm.trans hr2)
      rw [same, hr2v]; rfl
    exact ⟨start, hstart, hsent, rfl⟩

end

end TcpLayerCookieSeatedPremises
