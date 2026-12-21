import RfcAcceptance
import Library
import LayerRfc.Form
import RfcRefines
import TcpLayer.Lemmas.Cookie.NoRebuilt
import TcpLayer.Step.Dispatch.CookieAbsentRfc
import TcpLayer.Step.Dispatch.CookieAdmissionRfc
import TcpLayer.Top.CallForm.TcpMeetsRfc
import TcpLayer.Top.Assembly.TcpMeetsRfcOfPhases
import TcpLayer.Step.Start.TcpStartsNetDefault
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

/-! # RFC acceptance: the whole TCP layer

The whole-layer theorem `TcpLayerTop.tcp_meets_rfc` and the cookie
admission theorems, each checked against the TCP spec, and the
`#stack_shape` check of `TcpLayerTopAssembly.tcp_meets_rfc_of_phases`. The
examples are in `LayerTcpAcceptance/Top.lean`. See
`core/verification/README.md`, "The RFC acceptance test". -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp TcpSegmentCheck

namespace TcpLayerAcceptance

/-! ## Whole-layer TCP top theorem (`TcpLayerTop.tcp_meets_rfc`) -/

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
  (pin := 13416670637635725598)

#rfc_acceptance TcpLayerDispatch.cookie_absent_rfc
  (witness := ⟨Unit, Slice U8, Slice assemble.Run, Unit, Slice Owed, topMem, topHost, rfl, v4,
    dummyDecoded, ackSegR, .Taken, 0#u64, 0#u32, 0#usize, trivial⟩)
  (mutant cookie.Tcp.cookie_overflow := fun _ s _ _ _ _ _ => ok (some .Cookie, s))
  (refutes := fun claim => by
    have h := (claim (mem := topMem) topHost rfl v4 dummyDecoded ackSegR .Taken 0#u64 0#u32 0#usize).1
    cases Library.ok_inj h)
  (pin := 6256770771781644993)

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
    fun {M Bf Rn Rw Ow} mem =>
      { Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple mem with
        arrive := fun self _ _ => ok (.Done, self) })
  (refutes := fun claim => by
    obtain ⟨Rel, hRel0, hMeets⟩ := claim topMem topCfgOf () 0 topEndpointCfg topHost 0#usize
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
    -- Step 1: deliver a valid 20-byte IPv4 ACK in CLOSED; the mutant silently drops it.
    let b1 : fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)) := .Upward (.Transport 6#u8 ackDg)
    obtain ⟨a1, s1, harr1, -, hor1⟩ := hMeets.arrive 0#u64 b1 hRel0
    rw [Result.ok.injEq, Prod.mk.injEq] at harr1
    obtain ⟨rfl, rfl⟩ := harr1
    rcases hor1 with ⟨es1, hRel1, hat1, hon1, -, -⟩ | ⟨-, hOwes, -⟩
    swap
    · rcases hOwes with ⟨hd, s', hp⟩ | ⟨s₁, hub, hd, s', hp⟩
      · change Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare topMem topHost 0#u64 = _ at hp
        rw [topHost_prepare_none] at hp
        simp at hp
      · change Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked topMem topHost = _ at hub
        rw [topHost_unblocked, Result.ok.injEq] at hub
        subst hub
        change Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare topMem topHost 0#u64 = _ at hp
        rw [topHost_prepare_none] at hp
        simp at hp
    have hRel1 := hRel1 (by intro c; cases c)
    -- Step 2: `prepare` on the unchanged empty host returns `none`, forcing `Finished`.
    obtain ⟨o2, s2, es2, hprep2, hRel2, hat2, -, hnone2⟩ := hMeets.prepare 0#u64 hRel1
    change Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare topMem topHost 0#u64 = _ at hprep2
    rw [topHost_prepare_none] at hprep2
    rw [Result.ok.injEq, Prod.mk.injEq] at hprep2
    obtain ⟨rfl, rfl⟩ := hprep2
    simp only [List.nil_append] at hat2 hnone2 hRel2
    have hrec0 : (TcpProtoSpec.HostCalls.form fictionet_interface_datagrams.IcmpMessage topCfgOf () 0 topEndpointCfg).Recoverable [] 0 :=
      TcpProtoSpec.HostCalls.recoverable_of_hostFinished TcpProtoSpec.HostForm.form_finished_nil rfl rfl List.Pairwise.nil
        (fun _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ h => by cases h)
        (fun _ _ h => by cases h) (fun _ _ _ _ h => by simp at h) 0
    have hclk0 : (TcpProtoSpec.HostCalls.form fictionet_interface_datagrams.IcmpMessage topCfgOf () 0 topEndpointCfg).clock [] 0#u64 = 0 := rfl
    have hrec1 : (TcpProtoSpec.HostCalls.form fictionet_interface_datagrams.IcmpMessage topCfgOf () 0 topEndpointCfg).Recoverable es1 0 := by
      rw [hclk0] at hon1
      simpa using hon1 hrec0
    have hlat_of_at : ∀ l : List (TcpProtoSpec.HostCalls.CallsEv fictionet_interface_datagrams.IcmpMessage),
        (TcpProtoSpec.HostCalls.form fictionet_interface_datagrams.IcmpMessage topCfgOf () 0 topEndpointCfg).At 0 l →
        (TcpProtoSpec.HostCalls.form fictionet_interface_datagrams.IcmpMessage topCfgOf () 0 topEndpointCfg).latest l = 0 := by
      intro l hl
      induction l with
      | nil => rfl
      | cons x xs ih =>
        simp only [Machines.Rfc.latest]
        have hx0 : ((TcpProtoSpec.HostCalls.form fictionet_interface_datagrams.IcmpMessage topCfgOf () 0 topEndpointCfg).time x).getD 0 = 0 := by
          cases ht : (TcpProtoSpec.HostCalls.form fictionet_interface_datagrams.IcmpMessage topCfgOf () 0 topEndpointCfg).time x with
          | none => rfl
          | some t => rw [hl x List.mem_cons_self t ht]; rfl
        rw [hx0, ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))]
        rfl
    have hlat1 : (TcpProtoSpec.HostCalls.form fictionet_interface_datagrams.IcmpMessage topCfgOf () 0 topEndpointCfg).latest es1 = 0 := by
      rw [hclk0] at hat1
      exact hlat_of_at es1 hat1
    have hclk1 : (TcpProtoSpec.HostCalls.form fictionet_interface_datagrams.IcmpMessage topCfgOf () 0 topEndpointCfg).clock es1 0#u64 = 0 := by
      unfold Machines.Rfc.clock; rw [hlat1]; rfl
    have hlat2 : (TcpProtoSpec.HostCalls.form fictionet_interface_datagrams.IcmpMessage topCfgOf () 0 topEndpointCfg).latest (es1 ++ es2) = 0 := by
      rw [hclk0] at hat1
      rw [hclk1] at hat2
      exact hlat_of_at (es1 ++ es2) (fun e he => by
        rcases List.mem_append.mp he with h1 | h2
        · exact hat1 e h1
        · exact hat2 e h2)
    obtain ⟨hon2, hpull2⟩ := hnone2 trivial
    rw [hclk1] at hon2
    have hrec2_1 := hon2 hrec1
    have hrec2_0 := Machines.Rfc.Recoverable.mono hrec2_1
      (t := (TcpProtoSpec.HostCalls.form fictionet_interface_datagrams.IcmpMessage topCfgOf () 0 topEndpointCfg).latest (es1 ++ es2))
      (by rw [hlat2]; omega)
    have hfin := (hpull2 ⟨topHost, topHost_pull_nothing⟩).2 seq.FAR topHost_wake_far
      (by simp [seq.FAR_eq, core.num.U64.MAX, U64.max_eq, U64.rMax]) hrec2_0
    -- Extract Kept for `es := es1 ++ es2`.
    have k2 := hMeets.kept hRel2
    have hdown_nil : (es1 ++ es2).flatMap TcpProtoSpec.HostCalls.CallsEv.down = [] := by
      have kd := k2.down
      simp only [Machines.Calls.answer, Machines.Calls.downs, Machines.Rfc.madeDown,
        TcpProtoSpec.HostCalls.form] at kd
      exact List.forall₂_nil_left_iff.mp kd
    have hab_nil : (es1 ++ es2).flatMap TcpProtoSpec.HostCalls.CallsEv.above = [] := by
      simpa [Machines.Calls.answer, Machines.Calls.tookAbove, TcpProtoSpec.HostCalls.form] using k2.above
    have hbel_one : (es1 ++ es2).flatMap TcpProtoSpec.HostCalls.CallsEv.below =
        [closedAckBelow] := by
      have kb := k2.below
      simp only [List.nil_append, Machines.Calls.answer, Machines.Calls.tookBelow,
        List.append_nil, b1, TcpProtoSpec.HostCalls.form] at kb
      rw [kb]
      rw [ackPacket_sl_val]
      simp only [ackDg]
      rfl
    exact closed_ack_not_finished (es1 ++ es2) hdown_nil hab_nil hbel_one
      (by
        rw [hclk0] at hat1
        rw [hclk1] at hat2
        intro e he
        rcases List.mem_append.mp he with h1 | h2
        · exact hat1 e h1
        · exact hat2 e h2)
      hfin)
  (pin := 16818908418630153389)

/-! Stage 3A `#stack_shape` verification on `TcpLayerTopAssembly.tcp_meets_rfc_of_phases`
with Check B2 witness `TcpLayerTopStart.tcp_starts_net_default`:
B2, B3, C1, C2, C3, C4 and the storage B1 checks pass. The remaining B1 items:
the start state is built by two constructor answers (`Tcp.new`, then
`Tcp.set_device_mtu`), the device MTU `range` premise, and the 4 phase
hypotheses `p1..p4` to be discharged by Phases 1–4, and what a RECEIVE
needs (`receive`). `tcp_meets_rfc_discharged` has all five. -/

/--
error: #stack_shape TcpLayerTopAssembly.tcp_meets_rfc_of_phases refused:
B1 (hypotheses): 2 hypotheses are constructor answers; the start state is built by one
B1 (hypotheses): range names [deviceMtu] and is not a constructor answer, a storage form [Machines.Storage.SliceLawful, Machines.Storage.RowsLawful, PoolProofs.Lawful] or a liveness form [Machines.Calls.Driven]: deviceMtu = 0#u32 ∨ 68 ≤ ↑deviceMtu ∧ ↑deviceMtu ≤ 65535
B1 (hypotheses): p1 names [cookieKey, mem, hBuf, hRuns, hRows, hOwed, config, key, deviceMtu] and is not a constructor answer, a storage form [Machines.Storage.SliceLawful, Machines.Storage.RowsLawful, PoolProofs.Lawful] or a liveness form [Machines.Calls.Driven]: TcpLayerTopAssembly.Phase1Handshake mem ⋯ config key cookieKey deviceMtu
B1 (hypotheses): p2 names [cookieKey, mem, hBuf, hRuns, hRows, hOwed, config, key, deviceMtu] and is not a constructor answer, a storage form [Machines.Storage.SliceLawful, Machines.Storage.RowsLawful, PoolProofs.Lawful] or a liveness form [Machines.Calls.Driven]: TcpLayerTopAssembly.Phase2Data mem ⋯ config key cookieKey deviceMtu
B1 (hypotheses): p3 names [cookieKey, mem, hBuf, hRuns, hRows, hOwed, config, key, deviceMtu] and is not a constructor answer, a storage form [Machines.Storage.SliceLawful, Machines.Storage.RowsLawful, PoolProofs.Lawful] or a liveness form [Machines.Calls.Driven]: TcpLayerTopAssembly.Phase3Close mem ⋯ config key cookieKey deviceMtu
B1 (hypotheses): p4 names [cookieKey, mem, hBuf, hRuns, hRows, hOwed, config, key, deviceMtu] and is not a constructor answer, a storage form [Machines.Storage.SliceLawful, Machines.Storage.RowsLawful, PoolProofs.Lawful] or a liveness form [Machines.Calls.Driven]: TcpLayerTopAssembly.Phase4Timers mem ⋯ config key cookieKey deviceMtu
B1 (hypotheses): receive names [cookieKey, mem, hBuf, hRuns, hRows, hOwed, config, key, deviceMtu] and is not a constructor answer, a storage form [Machines.Storage.SliceLawful, Machines.Storage.RowsLawful, PoolProofs.Lawful] or a liveness form [Machines.Calls.Driven]: ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (TcpProtoSpec.HostCalls.CallsEv fictionet_interface_datagrams.IcmpMessage)} {h : Lis …
-/
#guard_msgs in
#stack_shape TcpLayerTopAssembly.tcp_meets_rfc_of_phases
  (starts := TcpLayerTopStart.tcp_starts_net_default)

end TcpLayerAcceptance
