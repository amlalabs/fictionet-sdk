import TcpLayer.Lemmas.Handshake.Cookie.Seated.Match.Ctx
import TcpLayer.Lemmas.Handshake.Cookie.TraceBase
import TcpLayer.Lemmas.Handshake.Arrive.ListenSyn.Helpers

/-!
# The seated row's match: the retransmission bookkeeping

The rebuilt <SYN,ACK> is outstanding (RFC 4987 §3.6) and stalled since it was
sent, at the seat's time: `stalledSince` of SND.UNA is the <SYN,ACK>'s time,
the row's `una_since` (`accept_syn` sets it to the call's time). No probe was
sent (RFC 9293 §3.8.6.1), and the listener's log deferred nothing
(`deferredRtoOrigin`, `probeTransmissions`). `seat_retrans_sync` takes the
accepted row's R1 advice flag cleared as a premise (native `start_sending`
clears it, user.rs:237; the accept specs do not name it yet).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopFrame

set_option autoImplicit false
set_option linter.unusedSimpArgs false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerCookieSeatedPremises

variable {M Bf Rn Rw Ow : Type}
  {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : memory.Config}
  {key : Std.Array U8 32#usize} {l : List (CallsEv Msg)} {nm : Nat} {row accepted : conn.Conn Bf Rn}
  {inc : Inc Msg} {eff : U64} {sg : arrive.Seg} {ends : conn.Ends} {peerMss : U16} {peerIsn : U32} {net : Network}
  {tag : Cookie.Tag} {localMss : Nat} {p : Pair Address} {a : Agreed} {r : Rx} {rm : RecvMore}
  {s : Tx} {sm : SendMore} {y : Rx} {start sent : U64} {ackOwed : Bool}

local notation "SEAT" => Seat laws config key l nm row accepted inc eff sg ends peerMss peerIsn deviceMtu net tag localMss p a r rm s sm y start sent

/-- A listener log defers no first segment. -/
theorem deferredRtoOrigin_listen {bound : conn.Bound} (a : Agreed) {tr : List (Entry Msg)}
    (clean : ∀ e ∈ tr, TcpLayerTopHandshakeListenSynTrace.ListenEntryOk bound e) :
    deferredRtoOrigin a tr = none := by
  unfold deferredRtoOrigin
  apply TcpLayerCookieTrace.foldl_inv (fun o => o = none) _ none _ rfl
  intro pe hpe acc hacc
  have hok := clean _ (TcpLayerCookieTrace.prefixes_mem hpe)
  obtain ⟨pre, e⟩ := pe
  dsimp only at hok ⊢
  cases e <;> simp_all [TcpLayerTopHandshakeListenSynTrace.ListenEntryOk]

theorem Seat.occupiesIss (h : SEAT) : occupies s.seg (UInt32.ofNat start.val) = true := by
  unfold occupies
  rw [h.iss_u32]
  rw [← TcpProtoSpec.SerialEquivalence.inRange32_eq]
  unfold TcpProtoSpec.Before.inRange32
  have hsub0 : (s.seg.header.seq - s.seg.header.seq).toNat = 0 := by simp [UInt32.sub_self]
  rw [hsub0]
  have hlen1 : s.seg.segLen = 1 := by
    simp [Segment.segLen, h.op.shape.s_data, h.op.shape.s_flags, Cookie.synAckOnly]
  rw [hlen1]; decide

theorem seat_retrans_sync (h : SEAT) (r1 : accepted.retrans.r1_advised = false) :
    SeatFld deviceMtu laws l nm accepted ackOwed start sent eff inc p a r rm s sm .retrans_sync := by
  intro _ _
  have hsplit : entries (seatInc inc p a r rm s sm).log =
      (entries inc.log ++ [Entry.received r rm]) ++ [Entry.sent s sm] := by
    rw [seatInc_entries]; simp
  have hpr : proj (entries inc.log ++ [Entry.received r rm]) = [.received r] := by
    rw [TcpLayerCookieTrace.proj_append', show proj (entries inc.log) = [] from h.op.clean.1]; rfl
  have hp0 : proj (entries inc.log) = [] := h.op.clean.1
  have hsr : sndState a [Event.received r] = SndState.init := TcpLayerCookieTrace.sndState_r a r
  have hout : outstanding (sndState a [Event.received r]) (UInt32.ofNat start.val) = false := by
    rw [hsr]; rfl
  refine ⟨?_, ?_, ?_⟩
  · show stalledSince a (entries (seatInc inc p a r rm s sm).log) (UInt32.ofNat start.val) =
      some accepted.retrans.una_since.val
    rw [hsplit, stalledSince_append_singleton, stalledSince_append_singleton]
    simp only [hpr, hout]
    have hss : streamSend a [Event.received r] s.seg = true := by
      simp [streamSend, TcpLayerCookieTrace.s_rst h.op.shape, keepAliveForm, hsr, SndState.init]
    rw [hss, h.occupiesIss, h.acc.unaSince, h.op.synAckAt, h.op.ackAt]
    rfl
  · intro _
    show rtoProbeSince a (entries (seatInc inc p a r rm s sm).log) (UInt32.ofNat start.val) =
      (if accepted.retrans.probe_since = seq.FAR then none else some accepted.retrans.probe_since.val)
    have hfar : (if accepted.retrans.probe_since = seq.FAR then none
        else some accepted.retrans.probe_since.val : Option Nat) = none := by
      simp [h.acc.probeSince]
    rw [hfar]
    have hdef : deferredRtoOrigin a (entries (seatInc inc p a r rm s sm).log) = none := by
      rw [hsplit, deferredRtoOrigin_snoc_plain _ _ _ _ (isWindowProbe_false_of_streamSend (by
        simp [hpr, streamSend, TcpLayerCookieTrace.s_rst h.op.shape, keepAliveForm, hsr,
          SndState.init]))]
      unfold deferredRtoOrigin
      rw [prefixes_append_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have h0 := deferredRtoOrigin_listen (bound := row.bound) a h.op.clean.2.2.1
      unfold deferredRtoOrigin at h0
      rw [h0]
      have hnil : sndState a ([] : List Event) = SndState.init := rfl
      simp [hp0, earliestOutstanding, hnil, SndState.init, h.op.shape.r_flags, Cookie.synOnly]
    have hpt : (probeTransmissions a (entries (seatInc inc p a r rm s sm).log)
        (UInt32.ofNat start.val)).2 = none := by
      rw [hsplit, probeTransmissions_snoc_syn _ _ _ _ (TcpLayerCookieTrace.s_syn h.op.shape)]
      unfold probeTransmissions
      rw [prefixes_append_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]
      simp only [hpr, hout]
      simp
    unfold rtoProbeSince
    rw [hdef, hpt]
    rfl
  · intro hr
    change accepted.retrans.r1_advised = true at hr
    rw [r1] at hr; cases hr

end TcpLayerCookieSeatedPremises
