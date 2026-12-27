import RfcAcceptance
import IpLayer.Lemmas.SpecFields.WireFacts
import UdpLayer.Top.CallForm
import UdpLayer.Top.Rfc.Send
import UdpLayer.Top.Rfc.Take
import LayerUdpAcceptance.Take
import LayerUdpAcceptance.Send
import LayerUdpAcceptance.Bound
import LayerUdpAcceptance.Resolution
import UdpLayer.Record.Clause.Host
import UdpLayer.Record.Clause.Proto
import UdpLayer.Record.Build.BindRequest
import UdpLayer.Record.Build.Config
import UdpLayer.Record.Build.PortUnreachable
import UdpLayer.Record.Build.ReceivePort

/-! # RFC acceptance: the UDP layer

The top theorems of `crates/layers/udp`, each checked against the UDP spec
(`rfc/udp`: `UdpProtoSpec`, `UdpHostSpec`). The
examples are the worked datagram of `UdpProtoSpec`: from 192.0.2.1 port 1234
to 198.51.100.2 port 53, the data "abc", Checksum 0x4A37. Each mutant gives a
wrong answer on it that the spec rules out. See `core/verification/README.md`,
"The RFC acceptance test".

The examples and the facts each theorem asks of them are in
`LayerUdpAcceptance/`: the storage (`Base`), the worked arrival (`Take`), the
datagram to send (`Send`), `net`'s default configuration (`Net`), binding
port 53 (`Bound`), and short runs of `rfc/udp` (`Runs`). -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc

namespace UdpLayerAcceptance

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

#rfc_acceptance take_rfc
  (witness := ⟨Unit, Slice Meta, Slice U8, Option Sock, Ads, memOne,
    exLayer, exDg, src4, dst4, sl exBytes, exState, exArrival, 1#usize, ex_ends, ex_bin, ex_bytes,
    ex_addr, ex_facts, (by decide +kernel), ex_del, ex_opt, ex_not_acquiring, lawfulS Meta, lawfulS U8, oneRow_R exLayer.rows, rfl, ex_ports,
    ex_wait, ex_queues, trivial⟩)
  (mutant Udp.take := fun {X M P R AD} _ self d => ok (.Refused (UdpBuild.portUnreachable d), self))
  (refutes := fun claim => by
    obtain ⟨r, self', hr, ctx, -, hm⟩ := claim memOne
      exLayer exDg src4 dst4 (sl exBytes) exState exArrival 1#usize ex_ends ex_bin ex_bytes ex_addr
      ex_facts (by decide +kernel) ex_del ex_opt ex_not_acquiring (lawfulS Meta) (lawfulS U8) (oneRow_R exLayer.rows) rfl ex_ports ex_wait
      ex_queues
    rw [Result.ok.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    obtain ⟨-, -, ⟨c, -, ⟨⟨d, hd, hun⟩, -⟩, -⟩, -⟩ := hm
    exact hun port53 (List.mem_singleton.2 rfl) (port53_receives c d hd))
  (pin := 11616151012305704329)

/-! ## Send -/

#rfc_acceptance send_rfc
  (witness := ⟨Unit, Slice Meta, Slice U8, Option Sock, Ads, memOne,
    .Off, sendLayer, rfl, 0#u64, 1#usize, lawfulS Meta, lawfulS U8, oneRow_law, rfl, rfl, rfl, send_queues, send_addrs, trivial⟩)
  (mutant Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit :=
    fun {X M P R AD} _ self _ out => ok (self, out))
  (refutes := fun claim => by
    obtain ⟨o, self1, -, hrows1, hm⟩ := claim memOne
      .Off sendLayer rfl 0#u64 1#usize (lawfulS Meta) (lawfulS U8) oneRow_law rfl rfl rfl send_queues send_addrs
    rcases o with _ | h
    · rcases hm with hall | ⟨i, s, met, m, hi, hrow, -, hmet, hmm, huns⟩
      · have h0 := hall 0#usize sock1234 (by decide) (by rw [hrows1]; rfl)
        cases h0
      · rw [hrows1] at hrow
        obtain ⟨-, hs⟩ := oneRow_some hi hrow
        simp only [sendLayer, Option.some.injEq] at hs
        subst hs
        simp only [memOne, refS, Result.ok.injEq, sock1234, exTx] at hmet
        subst hmet
        have hm1 : m = exMeta := by
          have := List.mem_of_getElem? hmm
          simpa [sl] using this
        subst hm1
        rcases huns with ⟨-, hs⟩ | ⟨⟨-, hboot⟩, -⟩ | ⟨-, hboot⟩ | hs
        · rw [ex_source_ok] at hs
          exact Bool.noConfusion (Result.ok_injective hs)
        · cases hboot
        · cases hboot
        · apply hs { hostAddresses := [], ownsSourcePort := true, chosenSource := none, route := [], mmsS := 1500 }
            { srcPort := 1234, destination := .v4 [198, 51, 100, 2] rfl, dstPort := 53,
              data := [97, 98, 99] } rfl rfl rfl (by decide) (by decide) rfl rfl rfl
          simp [Udp.Host.SendFits, Udp.Datagram.Fits, Udp.Host.lengthLimit,
            Udp.Host.effectiveOptionLen, Udp.Host.paddedOptionLen, Udp.Host.routingHeaderLen,
            Udp.headerLen, Udp.maxLength, Udp.Host.Address.isV4]
    · obtain ⟨-, i, s, met, pay, m, sp, sc, tos, hl, df, hi, hrow, -, hmet, -, hmm, hent, -, -, -, -, -,
        -, -, A, -, hall⟩ := hm
      rw [hrows1] at hrow
      obtain ⟨-, hs⟩ := oneRow_some hi hrow
      simp only [sendLayer, Option.some.injEq] at hs
      subst hs
      simp only [memOne, refS, Result.ok.injEq, sock1234, exTx] at hmet
      subst hmet
      have hm1 : m = exMeta := by
        have := List.mem_of_getElem? hmm
        simpa [sl] using this
      subst hm1
      simp only [exMeta, Entry.Outbound.injEq] at hent
      have hsp := hent.1
      obtain ⟨self2, out', hem, hlay, -⟩ := hall
        (Slice.from (List.replicate h.len.val 0#u8) (by rw [List.length_replicate]; scalar_tac))
        (by simp [Slice.length])
      rw [Result.ok.injEq, Prod.mk.injEq] at hem
      obtain ⟨-, rfl⟩ := hem
      rw [Slice.from_val] at hlay
      exact no_zeros _ _ _ hlay (by rw [← hsp]; rfl))
  (pin := 6657073916332615392)

/-! ## The UDP layer in the call form (`UdpLayerTop.udp_meets_rfc`) -/

/-- Non-vacuity witness: `net`'s real default UDP configuration (8 `Meta`
entries, 8192-byte rx and tx payload buffers, IPv4 source `10.0.0.1`, MTU 1500
`MMS_S = 1480/1460`) satisfies EVERY hypothesis of `UdpLayerTop.udp_meets_rfc`. -/
theorem net_default_8192_meets_rfc :
    type_of% (UdpLayerTop.udp_meets_rfc memOne (lawfulS Meta) (lawfulS U8) oneRow_lawful
      defaultConfig defaultHost defaultArenas initLayer udp_new_net_default) :=
  UdpLayerTop.udp_meets_rfc memOne (lawfulS Meta) (lawfulS U8) oneRow_lawful
    defaultConfig defaultHost defaultArenas initLayer udp_new_net_default

#print axioms net_default_8192_meets_rfc

#rfc_acceptance UdpLayerTop.udp_meets_rfc
  (witness := ⟨Unit, Slice Meta, Slice U8, Option Sock, Ads, memOne, lawfulS Meta, lawfulS U8,
    oneRow_lawful, defaultConfig, defaultHost, defaultArenas, initLayer, udp_new_net_default, trivial⟩)
  (mutant Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple :=
    fun {X M P R AD} inst =>
      { Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple inst with
        arrive := fun self _ _ => ok (.Done, self) })
  (refutes := fun claim => by
    obtain ⟨Rel, hRel0, hMeets⟩ := claim memOne (lawfulS Meta) (lawfulS U8) oneRow_lawful
      defaultConfig defaultHost defaultArenas initLayer udp_new_net_default
    -- Step 1: bind port 53 on handle 0.
    let qBind : fictionet_interface_datagrams_with_ports.ToUdp Usize (Slice U8) × Slice U8 :=
      (.Bind (UdpBuild.bindRequest 53#u16), emptySl)
    obtain ⟨ans1, s1, es1, hcall1, hRel1, -, -⟩ := hMeets.call 0#u64 qBind trivial hRel0
    dsimp only [qBind] at hcall1
    rw [show Udp.call memOne initLayer 0#u64 (.Bind (UdpBuild.bindRequest 53#u16)) emptySl =
      ok (some (.Bound (.Bound (UdpBuild.receivePort 53#u16)) (some 0#usize)), bound53Layer, emptySl) from init_bind53] at hcall1
    simp only [bind_ok] at hcall1
    change ok ((some (.Bound (.Bound (UdpBuild.receivePort 53#u16)) (some 0#usize)), emptySl), bound53Layer) =
      ok (ans1, s1) at hcall1
    rw [Result.ok.injEq, Prod.mk.injEq] at hcall1
    obtain ⟨rfl, rfl⟩ := hcall1
    -- Step 2: deliver the worked datagram; the mutant silently drops it.
    let b2 : fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)) := .Upward (.Transport 17#u8 exDg)
    have carrier : Udp.Host.udpArrivalEvidence b2 := by
      intro _
      exact ⟨IpLayerWireFacts.delivery4_unicast_below _ _ (by decide), fun _ => rfl⟩
    obtain ⟨a2, s2, harr2, -, hor2⟩ := hMeets.arrive 0#u64 b2 hRel1 carrier
    rw [Result.ok.injEq, Prod.mk.injEq] at harr2
    obtain ⟨rfl, rfl⟩ := harr2
    rcases hor2 with ⟨es2, hRel2, -, -, -, -⟩ | ⟨-, hOwes, -⟩
    swap
    · rcases hOwes with hOwes | hHeld
      · exact bound53_not_owes hOwes
      · exact bound53_not_heldBack hHeld
    have hRel2 := hRel2 (by intro c; cases c)
    -- Step 3: receive on handle 0 returns `none`.
    let qRecv : fictionet_interface_datagrams_with_ports.ToUdp Usize (Slice U8) × Slice U8 :=
      (.Receive 0#usize, emptySl)
    obtain ⟨ans3, s3, es3, hcall3, hRel3, -, -⟩ := hMeets.call 0#u64 qRecv trivial hRel2
    dsimp only [qRecv] at hcall3
    rw [show Udp.call memOne bound53Layer 0#u64 (.Receive 0#usize) emptySl =
      ok (some (.Received 0#usize none), bound53Layer, emptySl) from bound53_recv_none] at hcall3
    simp only [bind_ok] at hcall3
    change ok ((some (.Received 0#usize none), emptySl), bound53Layer) = ok (ans3, s3) at hcall3
    rw [Result.ok.injEq, Prod.mk.injEq] at hcall3
    obtain ⟨rfl, rfl⟩ := hcall3
    -- Extract the three step traces from Kept.
    have k0 := hMeets.kept hRel0
    have k1 := hMeets.kept hRel1
    have k2 := hMeets.kept hRel2
    have k3 := hMeets.kept hRel3
    obtain ⟨hb1, ha1, hu1, hd1⟩ := Machines.Calls.Kept.step k0 k1
    obtain ⟨hb2, ha2, hu2, hd2⟩ := Machines.Calls.Kept.step k1 k2
    obtain ⟨hb3, ha3, hu3, hd3⟩ := Machines.Calls.Kept.step k2 k3
    obtain ⟨read1below, read1above, read1up, read1down⟩ := ordinary_reads es1
    obtain ⟨read2below, read2above, read2up, read2down⟩ := ordinary_reads es2
    obtain ⟨read3below, read3above, read3up, read3down⟩ := ordinary_reads es3
    change es1.flatMap Udp.Host.ResolutionEvent.below = [] at hb1
    change es2.flatMap Udp.Host.ResolutionEvent.below = [.inl (.arrival (Udp.Host.udpArrivalOf exDg))] at hb2
    change es3.flatMap Udp.Host.ResolutionEvent.below = [] at hb3
    have ordinary_below1 := read1below.trans (congrArg (List.filterMap ordinaryInput) hb1)
    have ordinary_below2 := read2below.trans (congrArg (List.filterMap ordinaryInput) hb2)
    have ordinary_below3 := read3below.trans (congrArg (List.filterMap ordinaryInput) hb3)
    change es1.flatMap Udp.Host.ResolutionEvent.above = _ at ha1
    rw [← read1above] at ha1
    change List.Forall₂ _ _ (es1.flatMap Udp.Host.ResolutionEvent.up) at hu1
    rw [← read1up] at hu1
    change List.Forall₂ _ _ (es1.flatMap Udp.Host.ResolutionEvent.down) at hd1
    rw [← read1down] at hd1
    change es2.flatMap Udp.Host.ResolutionEvent.above = _ at ha2
    rw [← read2above] at ha2
    change List.Forall₂ _ _ (es2.flatMap Udp.Host.ResolutionEvent.up) at hu2
    rw [← read2up] at hu2
    change List.Forall₂ _ _ (es2.flatMap Udp.Host.ResolutionEvent.down) at hd2
    rw [← read2down] at hd2
    change es3.flatMap Udp.Host.ResolutionEvent.above = _ at ha3
    rw [← read3above] at ha3
    change List.Forall₂ _ _ (es3.flatMap Udp.Host.ResolutionEvent.up) at hu3
    rw [← read3up] at hu3
    change List.Forall₂ _ _ (es3.flatMap Udp.Host.ResolutionEvent.down) at hd3
    rw [← read3down] at hd3
    -- Each call contributes one ordinary event.
    have hu1' : (es1.filterMap ordinaryEvent).flatMap Udp.Host.Ev.up = [.result (.bind (.bound port53))] := by
      obtain ⟨u1, h1, hhead⟩ := forall₂_singleton_left hu1
      have hhead' : u1 = .result (.bind (.bound port53)) := hhead
      exact Eq.trans h1 (congrArg (fun x => [x]) hhead')
    have hd1' : (es1.filterMap ordinaryEvent).flatMap Udp.Host.Ev.down = [] := forall₂_nil_left hd1
    have hb1' : (es1.filterMap ordinaryEvent).flatMap Udp.Host.Ev.below = [] := ordinary_below1
    have ha1' : (es1.filterMap ordinaryEvent).flatMap Udp.Host.Ev.above = [.bind ⟨none, 53, none⟩] := ha1
    obtain ⟨e1, he1⟩ := single_above_up hb1' ha1' hu1' hd1' (fun e he => by
      cases e with
      | step ev r => cases ev <;> simp [Udp.Host.Ev.above, Udp.Host.Ev.up] at he ⊢
      | _ => simp [Udp.Host.Ev.above] at he)
    have single1 := he1.one
    have hae1 := he1.above
    have hue1 := he1.up
    have hb2' : (es2.filterMap ordinaryEvent).flatMap Udp.Host.Ev.below = [.arrival exArrivalTop] := by
      have h2 := ordinary_below2
      simpa only [ordinaryInput, List.filterMap_cons, List.filterMap_nil, ex_arrival_eq] using h2
    have ha2' : (es2.filterMap ordinaryEvent).flatMap Udp.Host.Ev.above = [] := ha2
    have hu2' : (es2.filterMap ordinaryEvent).flatMap Udp.Host.Ev.up = [] := forall₂_nil_left hu2
    have hd2' : (es2.filterMap ordinaryEvent).flatMap Udp.Host.Ev.down = [] := forall₂_nil_left hd2
    obtain ⟨e2, he2⟩ := single_below hb2' ha2' hu2' hd2'
    have single2 := he2.one
    have hbe2 := he2.below
    have hu3' : (es3.filterMap ordinaryEvent).flatMap Udp.Host.Ev.up = [.result (.received none)] := by
      obtain ⟨u3, h3, hhead⟩ := forall₂_singleton_left hu3
      have hhead' : u3 = .result (.received none) := hhead
      exact Eq.trans h3 (congrArg (fun x => [x]) hhead')
    have hd3' : (es3.filterMap ordinaryEvent).flatMap Udp.Host.Ev.down = [] := forall₂_nil_left hd3
    have hb3' : (es3.filterMap ordinaryEvent).flatMap Udp.Host.Ev.below = [] := ordinary_below3
    have ha3' : (es3.filterMap ordinaryEvent).flatMap Udp.Host.Ev.above = [.receive port53 (some 0)] := by
      have h3 : (es3.filterMap ordinaryEvent).flatMap Udp.Host.Ev.above = [.receive port53 (some 0)] := ha3
      exact h3
    obtain ⟨e3, he3⟩ := single_above_up hb3' ha3' hu3' hd3' (fun e he => by
      cases e with
      | step ev r => cases ev <;> simp [Udp.Host.Ev.above, Udp.Host.Ev.up] at he ⊢
      | _ => simp [Udp.Host.Ev.above] at he)
    have single3 := he3.one
    have hae3 := he3.above
    have hue3 := he3.up
    -- Invert the 3-step run of `Udp.Host.form`.
    obtain ⟨q3, hrun3⟩ := k3.allowed
    have plain := ordinary_run hrun3 (fun notice member => by
      change Sum.inr notice ∈ (([] ++ es1 ++ es2 ++ es3).flatMap Udp.Host.ResolutionEvent.below) at member
      simp [List.flatMap_append, hb1, hb2, hb3] at member)
    simp only [List.filterMap_append, List.nil_append,
      single1, single2, single3] at plain
    obtain ⟨q0, q1, q2, hrun⟩ := runs_triple plain
    obtain ⟨-, rfl⟩ := hrun.starts
    have hst1 := hrun.first
    have hst2 := hrun.second
    have hst3 := hrun.third
    -- Step 1: bind puts port53 in q1.host.ports, leaving held = [].
    cases e1 with
    | step ev1 r1 =>
      cases ev1 <;> simp [Udp.Host.Ev.above] at hae1
      cases r1 <;> simp [Udp.Host.Ev.up] at hue1
      subst hue1
      obtain ⟨-, -, -, ⟨-, hq1host⟩, -, -, -⟩ := hst1
      -- Step 2: arrival must deliver to port53, putting an entry in q2.host.held.
      cases e2 with
      | step ev2 r2 =>
        cases ev2 with
        | arrival set2 a2 =>
          simp only [Udp.Host.Ev.below, List.cons.injEq, Udp.Host.FromIp.arrival.injEq,
            and_true] at hbe2
          subst hbe2
          obtain ⟨hset2, -, -, hstep2, -, -, -⟩ := hst2
          have hset2' : set2 = { receiveBuffer := some 8192 } := hset2
          subst hset2'
          cases r2 with
          | arrival ar =>
            obtain ⟨⟨ctx, hctx, hall2⟩, hq2host⟩ := hstep2
            cases ar with
            | reject e l z =>
              exact ex_arrival_no_reject ctx hctx e l z hall2
            | unclaimed _ =>
              obtain ⟨⟨d, hd, hun⟩, -⟩ := hall2
              exact hun port53 (by rw [hq1host]; simp) (port53_receives ctx d hd)
            | lost p d =>
              replace hall2 := UdpClause.lost_iff.mp hall2
              have hacc := hall2.receive
              rcases hall2.cause with hwait | hex
              · obtain ⟨hl, hmem, -⟩ := hwait
                rw [hq1host] at hmem
                cases hmem
              · obtain ⟨h, hacc⟩ := UdpClause.receive_accept_iff.mp hacc
                have hp := hacc.header
                have hdata := hacc.data
                have he : Udp.parseHeader exArrivalTop.bytes = some ⟨1234, 53, 11, 0x4A37⟩ := by decide
                rw [he, Option.some.injEq] at hp
                subst hp
                have hdlen : d.data.length = 3 := by rw [hdata]; decide
                have hlt : 8192 < exArrivalTop.options.length + d.data.length := hex.2
                have hopt0 : exArrivalTop.options.length = 0 := rfl
                omega
            | deliver p d opts tos =>
              have hpmem := (UdpClause.deliver_iff.mp hall2).port_held
              rw [hq1host] at hpmem
              simp only [List.mem_singleton] at hpmem
              subst hpmem
              -- Step 3: receive port53 returned none, contradicting held ≠ [].
              cases e3 with
              | step ev3 r3 =>
                cases ev3 <;> simp [Udp.Host.Ev.above] at hae3
                obtain ⟨rfl, -⟩ := hae3
                cases r3 <;> simp [Udp.Host.Ev.up] at hue3
                subst hue3
                obtain ⟨-, -, -, ⟨held', ⟨hnone, -⟩, -⟩, -, -, -⟩ := hst3
                exact hnone ⟨port53, d, opts, tos⟩ (by
                  rw [hq2host, hq1host]
                  simp [Udp.Host.State.afterArrival]) rfl
              | _ => simp [Udp.Host.Ev.above] at hae3
          | _ => cases hstep2
        | _ => simp [Udp.Host.Ev.below] at hbe2
      | _ => simp [Udp.Host.Ev.below] at hbe2
    | _ => simp [Udp.Host.Ev.above] at hae1)
  (pin := 5713321234404620667)

end UdpLayerAcceptance

/-! The shape of the top theorem (`#stack_shape`): accepted.
`#guard_msgs` fails this file if the shape report changes. -/

/--
info: #stack_shape UdpLayerTop.udp_meets_rfc: accepted
constructor: start, fictionet_layer_udp.Udp.new on [mem, config, host, arenas] builds s₀
form: Machines.Calls.MeetsRfc
storage: hM, Machines.Storage.SliceLawful
storage: hP, Machines.Storage.SliceLawful
storage: hRows, Machines.Storage.RowsLawful
starts: UdpLayerAcceptance.udp_starts_net_default
-/
#guard_msgs in
#stack_shape UdpLayerTop.udp_meets_rfc (starts := UdpLayerAcceptance.udp_starts_net_default)

/-! B3 on this theorem: the same statement for one closed configuration,
a `Config` written in place, is refused: the theorem is for every
configuration the constructor accepts. The memory dictionary `mem` stays a
binder. `#guard_msgs` fails this file if the refusal changes. -/

namespace UdpLayerAcceptance

theorem udp_fixed_config
    (hM : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hP : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst
      mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (host : memory.HostConfig) (arenas : memory.Arenas X M P R AD) (s₀ : Udp X M P R AD)
    (start : Udp.new mem (UdpBuild.config 1#usize 8#usize 8192#usize) host arenas = ok (some s₀)) :
    type_of% (UdpLayerTop.udp_meets_rfc mem hM hP hRows (UdpBuild.config 1#usize 8#usize 8192#usize) host
      arenas s₀ start) :=
  UdpLayerTop.udp_meets_rfc mem hM hP hRows _ host arenas s₀ start

/--
error: #stack_shape UdpLayerAcceptance.udp_fixed_config refused:
B3 (every configuration): the constructor's argument { sockets := 1#usize, entries := 8#usize, payload_bytes := 8192#usize } is not a binder, so it fixes the configuration; the theorem is for every configuration the constructor accepts
B3 (every configuration): the form's argument r fixes the value 1#usize; a literal stands only as a bound
B3 (every configuration): the form's argument r fixes the value 8#usize; a literal stands only as a bound
B3 (every configuration): the form's argument r fixes the value 8192#usize; a literal stands only as a bound
-/
#guard_msgs in
#stack_shape udp_fixed_config (starts := udp_starts_net_default)

end UdpLayerAcceptance

/-! The report of checks C5, C6, C7 and of the readings' configuration (B3, E):
`#stack_shape_report` (`RfcAcceptance.lean`, "The shape report").
Report only: it prints what it reads and fails no build, so it has no
`#guard_msgs`. -/
#stack_shape_report UdpLayerTop.udp_meets_rfc
