import RfcAcceptance
import Library
import LayerRfc.Form
import RfcRefines
import TcpLayer.Lemmas.Cookie.NoRebuilt
import TcpLayer.Step.Dispatch.CookieAbsentRfc
import TcpLayer.Step.Dispatch.CookieAdmissionRfc
import TcpLayer.Top.CallForm.TcpMeetsRfc
import TcpProtoSpec
import RfcFormTcp
import RfcFormTcp.Theorems
import RfcFormTcpHost
import RfcFormTcpHost.Facts4
import TcpWireSpec
import RfcFormTcpCalls
import RfcFormTcpCalls.Bridge
import TcpProtoSpec.Lookup
import TcpLayer.Effect.Seq.Constants
import RfcAcceptance
import TcpLayer.Effect.Tcp.TakeGeneral
import TcpLayer.Lemmas.Scoreboard
import TcpSegmentCheck
import LayerTcpAcceptance.Segments
import LayerTcpAcceptance.Calls
import LayerTcpAcceptance.Top
import LayerTcpAcceptance.ClosedAck
import LayerTcpAcceptance.DroppedArrival

/-! # RFC acceptance: the cookie admission theorems of TCP, and TCP with no API

The cookie admission theorems and `TcpLayerTop.tcp_meets_rfc`, each checked against the TCP spec.
`TcpLayerTop.tcp_meets_rfc` is about a host that never opens a connection. The release theorem of
the layer, `TcpTop.tcp_meets_rfc`, is checked in `LayerTcpAcceptanceRelease.lean`.
The examples are in `LayerTcpAcceptance/Top.lean`. See
`core/verification/README.md`, "The RFC acceptance test". -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp TcpSegmentCheck

namespace TcpLayerAcceptance

#rfc_acceptance TcpLayerDispatch.cookie_admission_rfc
  (witness := ⟨Unit, Slice U8, Slice assemble.Run, Unit, Slice Owed, topMem, keyedTop,
    { key := Std.Array.repeat 32#usize 0#u8 }, rfl, v4, dummyDecoded, ackSegR, 0#u64, 0#u32, none,
    keyedTop, keyedTop_overflow, trivial⟩)
  (mutant cookie.Tcp.cookie_overflow := fun _ s _ _ _ _ _ => ok (some .Dropped, s))
  (refutes := fun claim => by
    have h := (claim (mem := topMem) keyedTop { key := Std.Array.repeat 32#usize 0#u8 } rfl v4
      dummyDecoded ackSegR 0#u64 0#u32 (some .Dropped) keyedTop rfl).2.2.1
    rcases h.mp rfl with ⟨-, ⟨at_, hslot⟩, -⟩ | ⟨-, ⟨at_, hslot⟩, -⟩ <;>
      (rw [top_slot_none] at hslot; cases Library.ok_inj hslot))
  (pin := 2442758736432786188)

#rfc_acceptance TcpLayerDispatch.cookie_absent_rfc
  (witness := ⟨Unit, Slice U8, Slice assemble.Run, Unit, Slice Owed, topMem, topHost, rfl, v4,
    dummyDecoded, ackSegR, .Taken, 0#u64, 0#u32, 0#usize, trivial⟩)
  (mutant cookie.Tcp.cookie_overflow := fun _ s _ _ _ _ _ => ok (some .Cookie, s))
  (refutes := fun claim => by
    have h := (claim (mem := topMem) topHost rfl v4 dummyDecoded ackSegR .Taken 0#u64 0#u32 0#usize).1
    cases Library.ok_inj h)
  (pin := 6256770771781644993)

/-! ## TCP with no API, from closed rows (`TcpLayerTop.tcp_meets_rfc`) -/

#rfc_acceptance TcpLayerTop.tcp_meets_rfc
  (witness := ⟨Unit, Slice U8, Slice assemble.Run, Unit, Slice Owed, Unit, topMem, topCfgOf, (), 0, topEndpointCfg,
    topHost, 0#usize,
    ⟨id, fun _ => rfl, fun _ => ⟨id, rfl, fun _ _ => rfl⟩⟩,
    ⟨fun _ _ => ⟨none, fun _ => (), rfl, rfl⟩,
     fun _ _ _ _ h => by simp [topMem, emptyRows] at h,
     fun _ _ _ _ _ => rfl,
     fun t _ _ _ => Subsingleton.elim _ _⟩,
    rfl,
    fun places hp => by
      simp only [topMem, asRefOwed, topHost, testHost, sl1, Result.ok.injEq] at hp
      subst hp
      exact ⟨by simp [topHost, testHost, Slice.length], by simp [Slice.length]; scalar_tac⟩,
    rfl, rfl, (by simp [topHost, testHost, seq.FAR_val]), rfl,
    fun i _ hi => by simp at hi,
    trivial⟩)
  (mutant Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple :=
    fun mem => dropsArrivals mem)
  (refutes := fun claim => by
    obtain ⟨Rel, start, meets⟩ := claim topMem topCfgOf () 0 topEndpointCfg topHost 0#usize
      ⟨id, fun _ => rfl, fun _ => ⟨id, rfl, fun _ _ => rfl⟩⟩
      ⟨fun _ _ => ⟨none, fun _ => (), rfl, rfl⟩,
       fun _ _ _ _ h => by simp [topMem, emptyRows] at h,
       fun _ _ _ _ _ => rfl,
       fun t _ _ _ => Subsingleton.elim _ _⟩
      rfl
      (fun places hp => by
        simp only [topMem, asRefOwed, topHost, testHost, sl1, Result.ok.injEq] at hp
        subst hp
        exact ⟨by simp [topHost, testHost, Slice.length], by simp [Slice.length]; scalar_tac⟩)
      rfl rfl (by simp [topHost, testHost, seq.FAR_val]) rfl
      (fun i _ hi => by simp at hi)
    have fresh : (TcpProtoSpec.HostCalls.form fictionet_interface_datagrams.IcmpMessage topCfgOf () 0
        topEndpointCfg).Recoverable [] 0 :=
      TcpProtoSpec.HostCalls.recoverable_of_hostFinished TcpProtoSpec.HostForm.form_finished_nil rfl
        rfl List.Pairwise.nil (fun _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ h => by cases h)
        (fun _ _ h => by cases h) (fun _ _ _ _ h => by simp at h) 0
    obtain ⟨l, timed, finished, kept⟩ :=
      finished_after_drop meets start fresh (.Upward (.Transport 6#u8 ackDg)) nofun
    refine closed_ack_not_finished l ?_ ?_ ?_ timed finished
    · have down := kept.down
      simp only [Machines.Calls.downs, Machines.Rfc.madeDown, TcpProtoSpec.HostCalls.form] at down
      exact List.forall₂_nil_left_iff.mp down
    · simpa [Machines.Calls.answer, Machines.Calls.tookAbove, TcpProtoSpec.HostCalls.form] using
        kept.above
    · have below := kept.below
      simp only [Machines.Calls.tookBelow, List.append_nil, TcpProtoSpec.HostCalls.form] at below
      rw [below, ackPacket_sl_val]
      simp only [ackDg]
      rfl)
  (pin := 10637329627107853323)

end TcpLayerAcceptance
