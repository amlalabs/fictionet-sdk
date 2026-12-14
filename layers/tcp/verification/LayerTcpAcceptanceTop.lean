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
    obtain ⟨-, ⟨at_, hslot⟩, -⟩ := h.mp rfl
    rw [top_slot_none] at hslot
    cases Library.ok_inj hslot)
  (pin := 13293400579227868868)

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
        (fun _ _ h => by cases h) 0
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
        [TcpProtoSpec.HostCalls.CallsBelow.host
          (TcpProtoSpec.HostForm.Below.segment (.v4 0xC0000201#32) (.v4 0xC6336402#32)
            { bytes := List.map (fun b : U8 => UInt8.ofNat b.val) (sl closedAckBytes).val,
              facts := { segment := (), broadcastDestination := false, sourceValid := true,
                         more := false, ce := false, returnRoute := none, sourceUnspecified := false },
              ip := { localAddress := .v4 0xC6336402#32, ipOptions := [] } })] := by
      have kb := k2.below
      simp only [List.nil_append, Machines.Calls.answer, Machines.Calls.tookBelow,
        List.append_nil, b1, TcpProtoSpec.HostCalls.form] at kb
      rw [kb]
      rw [ackPacket_sl_val]
      simp only [ackDg, sl_val]
      rfl
    obtain ⟨pre, e, post, hsplit, hfe, hpre_bel, -⟩ := flatMap_singleton_exists hbel_one
    obtain ⟨⟨cs, hreads, -⟩, hq0, -⟩ := hfin
    have hnodrop : ∀ e ∈ es1 ++ es2, ∀ t, e ≠ .droppedReply t := by
      rintro e he t rfl
      have hceil := TcpProtoSpec.HostCalls.owedFrom_droppedReply_at_ceiling hq0 he
      have hat1' := hat1
      have hat2' := hat2
      rw [hclk0] at hat1'
      rw [hclk1] at hat2'
      have h0 : t = 0 := by
        rcases List.mem_append.mp he with h1 | h2
        · exact hat1' _ h1 t rfl
        · exact hat2' _ h2 t rfl
      omega
    obtain ⟨-, hno_owe⟩ := owedFrom_ge_len TcpProtoSpec.HostCalls.OwedState.empty (es1 ++ es2) hdown_nil hnodrop TcpProtoSpec.HostCalls.OwedState.empty hq0
    have he_mem : e ∈ es1 ++ es2 := by rw [hsplit]; simp
    have he_not_owe := hno_owe e he_mem
    cases e with
    | closedOwe _ _ _ _ => simp [TcpProtoSpec.HostCalls.OwedState.empty] at he_not_owe
    | listenOwe _ _ _ _ _ => simp [TcpProtoSpec.HostCalls.OwedState.empty] at he_not_owe
    | cookieOwe _ _ _ _ => simp [TcpProtoSpec.HostCalls.OwedState.empty] at he_not_owe
    | connRstOwe _ _ _ _ _ _ _ => simp [TcpProtoSpec.HostCalls.OwedState.empty] at he_not_owe
    | abortOwe _ _ _ _ _ | keepAliveAbortOwe _ _ _ _ _ =>
      simp [TcpProtoSpec.HostCalls.OwedState.empty] at he_not_owe
    | flushAbort _ _ => simp [TcpProtoSpec.HostCalls.CallsEv.below] at hfe
    | sendReply _ _ _ _ => simp [TcpProtoSpec.HostCalls.CallsEv.below] at hfe
    | unsentReply _ _ _ _ reason => cases reason <;> simp [TcpProtoSpec.HostCalls.CallsEv.below, TcpProtoSpec.HostCalls.IpRefusal.below] at hfe
    | sendConnReply _ _ _ _ _ => simp [TcpProtoSpec.HostCalls.CallsEv.below] at hfe
    | unsentConnReply _ _ _ _ _ reason => cases reason <;> simp [TcpProtoSpec.HostCalls.CallsEv.below, TcpProtoSpec.HostCalls.IpRefusal.below] at hfe
    | unsentSeg _ _ _ _ reason => cases reason <;> simp [TcpProtoSpec.HostCalls.CallsEv.below, TcpProtoSpec.HostCalls.IpRefusal.below] at hfe
    | pathLimited _ _ _ _ _ _ => simp [TcpProtoSpec.HostCalls.CallsEv.below] at hfe
    | deferred _ _ => simp [TcpProtoSpec.HostCalls.CallsEv.below] at hfe
    | queueReport _ _ _ | release _ _ _ => simp [TcpProtoSpec.HostCalls.CallsEv.below] at hfe
    | negativeAdvice _ _ _ => simp [TcpProtoSpec.HostCalls.CallsEv.below] at hfe
    | pullReport _ _ _ => simp [TcpProtoSpec.HostCalls.CallsEv.below] at hfe
    | unmatchedIcmp _ _ | resolution _ => simp [TcpProtoSpec.HostCalls.CallsEv.below] at hfe
    | unmatchedPath _ _ _ _ _ => simp [TcpProtoSpec.HostCalls.CallsEv.below] at hfe
    | hostRefused _ _ _ => simp [TcpProtoSpec.HostCalls.CallsEv.below] at hfe
    | localSetting _ _ => simp [TcpProtoSpec.HostCalls.CallsEv.below] at hfe
    | clockTick _ => simp [TcpProtoSpec.HostCalls.CallsEv.below] at hfe
    | upperRefusal _ => simp [TcpProtoSpec.HostCalls.CallsEv.below] at hfe
    | droppedReply _ => simp [TcpProtoSpec.HostCalls.CallsEv.below] at hfe
    | host hev =>
      have htl : TcpProtoSpec.HostCalls.toHostLog (es1 ++ es2) =
          TcpProtoSpec.HostCalls.toHostLog pre ++ hev :: TcpProtoSpec.HostCalls.toHostLog post := by
        rw [hsplit, TcpProtoSpec.HostCalls.toHostLog_append]; rfl
      have hidx : (TcpProtoSpec.HostCalls.toHostLog (es1 ++ es2))[(TcpProtoSpec.HostCalls.toHostLog pre).length]? = some hev := by
        rw [htl, List.getElem?_append_right (Nat.le_refl _)]
        simp
      have hevok := hreads.2.1 (TcpProtoSpec.HostCalls.toHostLog pre).length hev hidx
      have htake : (TcpProtoSpec.HostCalls.toHostLog (es1 ++ es2)).take (TcpProtoSpec.HostCalls.toHostLog pre).length =
          TcpProtoSpec.HostCalls.toHostLog pre := by
        rw [htl, List.take_left]
      rw [htake] at hevok
      cases hev with
      | refused _ _ _ _ => simp [TcpProtoSpec.HostCalls.CallsEv.below, TcpProtoSpec.HostForm.HostEv.below] at hfe
      | cookie _ _ _ => simp [TcpProtoSpec.HostForm.EvOk] at hevok
      | cookieHeld _ _ => simp [TcpProtoSpec.HostForm.EvOk] at hevok
      | discarded _ src dst s err =>
        simp only [TcpProtoSpec.HostCalls.CallsEv.below, TcpProtoSpec.HostForm.HostEv.below,
          TcpProtoSpec.HostCalls.hostBelowToCalls, List.map_cons, List.map_nil, List.cons.injEq,
          TcpProtoSpec.HostCalls.CallsBelow.host.injEq, TcpProtoSpec.HostForm.Below.segment.injEq, and_true] at hfe
        obtain ⟨rfl, rfl, rfl⟩ := hfe
        obtain ⟨-, net, hnet, hdrop⟩ := hevok
        simp only [TcpProtoSpec.HostForm.network, Option.some.injEq] at hnet
        subst hnet
        unfold TcpProtoSpec.Received at hdrop
        cases err with
        | tooShort => simp [TcpProtoSpec.HasError, TcpProtoSpec.fixedHeaderLen, sl, closedAckBytes] at hdrop
        | tooLong => simp [TcpProtoSpec.HasError, TcpProtoSpec.maxSegmentLen, sl, closedAckBytes] at hdrop
        | dataOffsetTooSmall => revert hdrop; simp [TcpProtoSpec.HasError, sl, closedAckBytes]; decide +kernel
        | dataOffsetBeyondSegment => revert hdrop; simp [TcpProtoSpec.HasError, sl, closedAckBytes]; decide +kernel
        | badChecksum => revert hdrop; simp [TcpProtoSpec.HasError, sl, closedAckBytes]; decide +kernel
        | illegalOptionLength k =>
          have hpo : TcpProtoSpec.parseOptions (TcpProtoSpec.optionArea
              (List.map (fun b : U8 => UInt8.ofNat b.val) closedAckBytes)) = .ok [] := by
            decide +kernel
          have h6 := hdrop.2.2.2.2.2
          rw [sl_val, hpo] at h6
          cases h6
        | nonZeroPadding =>
          have hpo : TcpProtoSpec.parseOptions (TcpProtoSpec.optionArea
              (List.map (fun b : U8 => UInt8.ofNat b.val) closedAckBytes)) = .ok [] := by
            decide +kernel
          have h6 := hdrop.2.2.2.2.2
          rw [sl_val, hpo] at h6
          cases h6
      | ignored _ a =>
        simp only [TcpProtoSpec.HostCalls.CallsEv.below, TcpProtoSpec.HostForm.HostEv.below,
          TcpProtoSpec.HostCalls.hostBelowToCalls, List.map_cons, List.map_nil, List.cons.injEq,
          TcpProtoSpec.HostCalls.CallsBelow.host.injEq, TcpProtoSpec.HostForm.Below.segment.injEq, and_true] at hfe
        obtain ⟨-, -, hs⟩ := hfe
        obtain ⟨-, ⟨net, -, hacc⟩, hdisp⟩ := hevok
        have hhdr : a.seg.header = TcpProtoSpec.parseHeader (List.map (fun b : U8 => UInt8.ofNat b.val) (sl closedAckBytes).val) := by
          rw [hs] at hacc; exact hacc.2.2.2.2.2.1
        have hds : TcpProtoSpec.Lookup.discardsIngress a.arrival = true := hdisp
        simp only [TcpProtoSpec.Lookup.discardsIngress, TcpProtoSpec.discardsBroadcast,
          TcpProtoSpec.discardsSyn, TcpProtoSpec.HostForm.Arriving.arrival, hhdr, hs, sl_val] at hds
        have hsyn_f : (TcpProtoSpec.parseHeader (List.map (fun b : U8 => UInt8.ofNat b.val) closedAckBytes)).flags.syn = false := by
          decide +kernel
        rw [hsyn_f] at hds
        simp at hds
      | closed _ a reply =>
        simp only [TcpProtoSpec.HostCalls.CallsEv.below, TcpProtoSpec.HostForm.HostEv.below,
          TcpProtoSpec.HostCalls.hostBelowToCalls, List.map_cons, List.map_nil, List.cons.injEq,
          TcpProtoSpec.HostCalls.CallsBelow.host.injEq, TcpProtoSpec.HostForm.Below.segment.injEq, and_true] at hfe
        obtain ⟨-, -, hs⟩ := hfe
        have hrep_none : reply = none := by
          have hd_e := flatMap_nil_elem hdown_nil _ he_mem
          cases reply with
          | none => rfl
          | some r => simp [TcpProtoSpec.HostCalls.CallsEv.down, TcpProtoSpec.HostForm.HostEv.down] at hd_e
        subst hrep_none
        obtain ⟨-, ⟨net, -, hacc⟩, -, hdisp⟩ := hevok
        have hhdr : a.seg.header = TcpProtoSpec.parseHeader (List.map (fun b : U8 => UInt8.ofNat b.val) (sl closedAckBytes).val) := by
          rw [hs] at hacc; exact hacc.2.2.2.2.2.1
        have hcl : TcpProtoSpec.ClosedOk a.arrival none := hdisp.2.2
        simp only [TcpProtoSpec.ClosedOk, TcpProtoSpec.discardsSyn, TcpProtoSpec.discardsBroadcast,
          TcpProtoSpec.HostForm.Arriving.arrival, hhdr, hs, sl_val] at hcl
        have hsyn_f : (TcpProtoSpec.parseHeader (List.map (fun b : U8 => UInt8.ofNat b.val) closedAckBytes)).flags.syn = false := by
          decide +kernel
        have hrst_f : (TcpProtoSpec.parseHeader (List.map (fun b : U8 => UInt8.ofNat b.val) closedAckBytes)).flags.rst = false := by
          decide +kernel
        rw [hsyn_f, hrst_f] at hcl
        simp at hcl
      | listen _ nm a reply =>
        obtain ⟨-, -, -, l, -, hholds, -⟩ := hevok
        have hawaits : TcpProtoSpec.HostForm.awaitsAt nm (TcpProtoSpec.HostCalls.toHostLog pre) = none := by
          unfold TcpProtoSpec.HostForm.awaitsAt
          rw [List.getLast?_eq_none_iff, List.filterMap_eq_nil_iff]
          intro x hx
          have hmem_pre := subLog_mem nm (TcpProtoSpec.HostCalls.toHostLog pre) x hx
          have hmem_all : TcpProtoSpec.HostForm.HostEv.conn nm x ∈ TcpProtoSpec.HostCalls.toHostLog (es1 ++ es2) := by
            rw [htl]; exact List.mem_append_left _ hmem_pre
          have hab_all : (TcpProtoSpec.HostCalls.toHostLog (es1 ++ es2)).flatMap TcpProtoSpec.HostForm.HostEv.above = [] :=
            toHostLog_above_nil (es1 ++ es2) hab_nil
          have ha := flatMap_nil_elem hab_all _ hmem_all
          simp only [TcpProtoSpec.HostForm.HostEv.above, TcpProtoSpec.HostForm.Tagged.above,
            List.map_eq_nil_iff] at ha
          cases hxev : x.ev with
          | entry ent =>
            cases ent with
            | user _ uc => cases uc <;> simp [hxev, TcpProtoSpec.Ev.above] at ha ⊢
            | _ => simp [TcpProtoSpec.Ev.isOpen]
          | _ => simp [TcpProtoSpec.Ev.isOpen]
        have hlis0 := stateOf_none_listening (cs nm)
          (TcpProtoSpec.HostForm.subLog nm (TcpProtoSpec.HostCalls.toHostLog pre)).length
        unfold TcpProtoSpec.HostForm.Holds TcpProtoSpec.HostForm.recordAt at hholds
        rw [hawaits, hlis0] at hholds
        cases hholds
      | conn nm x =>
        have hpre_ab : pre.flatMap TcpProtoSpec.HostCalls.CallsEv.above = [] := by
          rw [hsplit, List.flatMap_append, List.append_eq_nil_iff] at hab_nil; exact hab_nil.1
        have hpre_dn : pre.flatMap TcpProtoSpec.HostCalls.CallsEv.down = [] := by
          rw [hsplit, List.flatMap_append, List.append_eq_nil_iff] at hdown_nil; exact hdown_nil.1
        have hpre_no_owe : ∀ z ∈ pre,
            (∀ t a r bs, z ≠ .closedOwe t a r bs) ∧ (∀ t nm a r bs, z ≠ .listenOwe t nm a r bs) ∧
            (∀ t nm p x m tx mr, z ≠ .connRstOwe t nm p x m tx mr) ∧
            (∀ t nm p tx mr, z ≠ .abortOwe t nm p tx mr) ∧
            (∀ t nm p tx mr, z ≠ .keepAliveAbortOwe t nm p tx mr) ∧
            (∀ t a r bs, z ≠ .cookieOwe t a r bs) := by
          intro z hz
          have hm := hno_owe z (by rw [hsplit]; exact List.mem_append_left _ hz)
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro t a r bs h; subst h; simp at hm
          · intro t nm a r bs h; subst h; simp at hm
          · intro t nm p x m tx mr h; subst h; simp at hm
          · intro t nm p tx mr h; subst h; simp at hm
          · intro t nm p tx mr h; subst h; simp at hm
          · intro t a r bs h; subst h; simp at hm
        have hab_pre := toHostLog_above_nil pre hpre_ab
        have hbel_pre := toHostLog_below_nil pre hpre_bel
        have hdown_pre := toHostLog_down_nil pre hpre_dn hpre_no_owe
        have hnm_mem : nm ∈ TcpProtoSpec.HostForm.names (TcpProtoSpec.HostCalls.toHostLog (es1 ++ es2)) := by
          rw [htl]
          have hna : ∀ l1 l2 : List (TcpProtoSpec.HostForm.HostEv fictionet_interface_datagrams.IcmpMessage),
              TcpProtoSpec.HostForm.names (l1 ++ l2) = TcpProtoSpec.HostForm.names l1 ++ TcpProtoSpec.HostForm.names l2 := by
            intro l1 l2; induction l1 with
            | nil => rfl
            | cons y ys ihy => cases y <;> simp [TcpProtoSpec.HostForm.names, ihy]
          rw [hna]
          simp [TcpProtoSpec.HostForm.names]
        have hrr := hreads.1 nm hnm_mem
        rw [htl] at hrr
        have hrec_empty : TcpProtoSpec.HostForm.recordAt cs (TcpProtoSpec.HostCalls.toHostLog pre) nm = ⟨[], []⟩ :=
          prefix_record_empty (TcpProtoSpec.HostCalls.toHostLog pre)
            (.conn nm x :: TcpProtoSpec.HostCalls.toHostLog post) cs nm hrr hab_pre hbel_pre hdown_pre
            (fun y hy en => TcpLayerCookie.not_rebuilt_of_reads hreads
              (by rw [htl, subLog_append]; exact List.mem_append_left _ hy) en)
        cases hxev : x.ev with
        | entry ent =>
          cases ent with
          | received r m =>
            cases hxp : x.pair <;>
              simp [hxev, hxp, TcpProtoSpec.HostForm.EvOk, TcpProtoSpec.HostCalls.CallsEv.below,
                TcpProtoSpec.HostForm.HostEv.below, TcpProtoSpec.HostCalls.hostBelowToCalls,
                TcpProtoSpec.HostForm.Tagged.below, TcpProtoSpec.Ev.below] at hfe hevok
            obtain ⟨w, -, hholds, -⟩ := hevok
            cases w <;> simp [TcpProtoSpec.HostForm.Holds, hrec_empty] at hholds
          | wire we =>
            cases we <;>
              simp [hxev, TcpProtoSpec.HostCalls.CallsEv.below, TcpProtoSpec.HostForm.HostEv.below,
                TcpProtoSpec.HostCalls.hostBelowToCalls, TcpProtoSpec.HostForm.Tagged.below,
                TcpProtoSpec.Ev.below] at hfe
          | _ =>
            simp [hxev, TcpProtoSpec.HostCalls.CallsEv.below, TcpProtoSpec.HostForm.HostEv.below,
              TcpProtoSpec.HostCalls.hostBelowToCalls, TcpProtoSpec.HostForm.Tagged.below,
              TcpProtoSpec.Ev.below] at hfe
        | dropped _ _ _ =>
          cases hxp : x.pair <;>
            simp [hxev, hxp, TcpProtoSpec.HostForm.EvOk, TcpProtoSpec.HostCalls.CallsEv.below,
              TcpProtoSpec.HostForm.HostEv.below, TcpProtoSpec.HostCalls.hostBelowToCalls,
              TcpProtoSpec.HostForm.Tagged.below, TcpProtoSpec.Ev.below, TcpProtoSpec.HostForm.Holds,
              hrec_empty] at hfe hevok
        | reset _ _ _ =>
          cases hxp : x.pair <;>
            simp [hxev, hxp, TcpProtoSpec.HostForm.EvOk, TcpProtoSpec.HostCalls.CallsEv.below,
              TcpProtoSpec.HostForm.HostEv.below, TcpProtoSpec.HostCalls.hostBelowToCalls,
              TcpProtoSpec.HostForm.Tagged.below, TcpProtoSpec.Ev.below, TcpProtoSpec.HostForm.Holds,
              hrec_empty] at hfe hevok
        | rebuilt _ =>
          simp [hxev, TcpProtoSpec.HostCalls.CallsEv.below, TcpProtoSpec.HostForm.HostEv.below,
            TcpProtoSpec.HostForm.Tagged.below, TcpProtoSpec.Ev.below] at hfe)
  (pin := 11109471494965844649)

/-! Stage 3A `#stack_shape` verification on `TcpLayerTopAssembly.tcp_meets_rfc_of_phases`
with Check B2 witness `TcpLayerTopStart.tcp_starts_net_default`:
B2, B3, C1, C2, C3, C4 and the storage B1 checks pass. The remaining B1 items:
the start state is built by two constructor answers (`Tcp.new`, then
`Tcp.set_device_mtu`), the device MTU `range` premise, and the 4 phase
hypotheses `p1..p4` to be discharged by Phases 1–4. -/

/--
error: #stack_shape TcpLayerTopAssembly.tcp_meets_rfc_of_phases refused:
B1 (hypotheses): 2 hypotheses are constructor answers; the start state is built by one
B1 (hypotheses): range names [deviceMtu] and is not a constructor answer, a storage form [Machines.Storage.SliceLawful, Machines.Storage.RowsLawful, PoolProofs.Lawful] or a liveness form [Machines.Calls.Driven]: deviceMtu = 0#u32 ∨ 68 ≤ ↑deviceMtu ∧ ↑deviceMtu ≤ 65535
B1 (hypotheses): p1 names [cookieKey, mem, hBuf, hRuns, hRows, hOwed, config, key, deviceMtu] and is not a constructor answer, a storage form [Machines.Storage.SliceLawful, Machines.Storage.RowsLawful, PoolProofs.Lawful] or a liveness form [Machines.Calls.Driven]: TcpLayerTopAssembly.Phase1Handshake mem ⋯ config key cookieKey deviceMtu
B1 (hypotheses): p2 names [cookieKey, mem, hBuf, hRuns, hRows, hOwed, config, key, deviceMtu] and is not a constructor answer, a storage form [Machines.Storage.SliceLawful, Machines.Storage.RowsLawful, PoolProofs.Lawful] or a liveness form [Machines.Calls.Driven]: TcpLayerTopAssembly.Phase2Data mem ⋯ config key cookieKey deviceMtu
B1 (hypotheses): p3 names [cookieKey, mem, hBuf, hRuns, hRows, hOwed, config, key, deviceMtu] and is not a constructor answer, a storage form [Machines.Storage.SliceLawful, Machines.Storage.RowsLawful, PoolProofs.Lawful] or a liveness form [Machines.Calls.Driven]: TcpLayerTopAssembly.Phase3Close mem ⋯ config key cookieKey deviceMtu
B1 (hypotheses): p4 names [cookieKey, mem, hBuf, hRuns, hRows, hOwed, config, key, deviceMtu] and is not a constructor answer, a storage form [Machines.Storage.SliceLawful, Machines.Storage.RowsLawful, PoolProofs.Lawful] or a liveness form [Machines.Calls.Driven]: TcpLayerTopAssembly.Phase4Timers mem ⋯ config key cookieKey deviceMtu
-/
#guard_msgs in
#stack_shape TcpLayerTopAssembly.tcp_meets_rfc_of_phases
  (starts := TcpLayerTopStart.tcp_starts_net_default)

end TcpLayerAcceptance
