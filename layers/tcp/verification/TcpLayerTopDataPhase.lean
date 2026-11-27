import TcpLayerTopCloseArriveUntaken
import TcpLayerTopDataArrivePrep
import TcpLayerTopDataGeneralGoSameAckReact
import TcpLayerTopDataTakeFast
import TcpLayerTopDataRecv
import TcpLayerTopDataSend

open Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopFrame TcpLayerTopDataGeneralProcEvs
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralGoHost (takeSeg)
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataRunsMem (boardSeqs)
open TcpLayerSackInv (boardOf)
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopDataGeneralDefs

set_option autoImplicit false

namespace TcpLayerTopDataPhase

/-- A consumed general take yields the public arrival on either native
transport route. The folded route preserves the general result's row
observations, including the relation after its event suffix. -/
theorem arrive_selected_of_general_step {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl}
    {at_ : Usize} {row : conn.Conn Bf Rn} {hasFin : Bool}
    (rel : TcpTopRel mem laws config key s l h) (target : TargetsRow mem s b at_ row hasFin)
    (step : ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
        src dst net bytes sy (ce : Bool) base effective,
      let r := tcpHostForm config.receive_bytes key
      let t := r.clock l now
      let prelude : List (CallsEv Msg) := if ce then [] else [.clockTick t]
      b = .Upward (.Transport proto dg) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      syns_of dg = ok sy → ce_of net dg = ok ce →
      (if ce then base = s ∧ effective = now
       else TcpObsEq mem base (if now > s.clock then { s with clock := now } else s) ∧
         effective = (if now > s.clock then now else s.clock)) →
      TcpTopRel mem laws config key base (l ++ prelude) h →
      r.clock (l ++ prelude) effective = t →
      TargetsRow mem base b at_ row hasFin →
      ∃ i after es, Tcp.take_general mem base net bytes sy ce effective = ok (.Row i, after) ∧
        TcpTopRel mem laws config key after ((l ++ prelude) ++ es) (h ++ [.below b]) ∧
        r.At t es ∧ OnTime r (l ++ prelude) es t t) :
    ArriveObl mem laws config key s l h now b := by
  have selected := target
  obtain ⟨proto, dg, src, dst, net, bytes, decoded, sy, rfl, addr, network, datagram, decode,
    syns, _, _, _, _⟩ := selected
  obtain ⟨src', dst', net', bytes', _, marked, input, addr', network', datagram',
    _, readCe, inputBytes, inputLocal, broadcast, _, pairNet, below, clockOnly, _⟩ :=
      TcpLayerTopHandshakeArriveBase.arrive_transport_setup mem proto dg h
  rw [addr] at addr'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective addr')
  rw [network] at network'
  obtain rfl := Option.some.inj (Result.ok_injective network')
  rw [datagram] at datagram'
  obtain rfl := Result.ok_injective datagram'
  by_cases group : input.facts.broadcastDestination = true
  · obtain ⟨eff, clock, effVal, _, _⟩ := TcpLayerTopHandshakeSpecs.step_clock_spec mem s now
    have hostTime : ∀ event ∈ toHostLog l, ∀ time, event.time = some time →
        time ≤ (tcpHostForm config.receive_bytes key).clock l now := by
      intro event member time recorded
      have before := rel.clock_inv.host_time_le event member time recorded
      rw [rel.clock_inv.clock_eq] at before
      exact Nat.le_trans before (Nat.le_max_right _ _)
    obtain ⟨seg, wire, _⟩ := TcpLayerCalls.decode_received_rfc_detailed net bytes (.Ok decoded) decode
    have received : Received (TcpSegmentRfc.netOf net) (tcpOcts bytes.val) (.accept seg) := by
      cases net <;> exact wire
    exact TcpLayerTopHandshakeArriveBase.arrive_transport_group now eff proto dg src dst net
      bytes input seg rel effVal hostTime (clockOnly s now eff group clock) group
      inputBytes inputLocal pairNet below received
  have unicast := broadcast.symm.trans (Bool.eq_false_iff.mpr group)
  have done : ∀ {i ce after es}, ce_of net dg = ok ce →
      Tcp.take_with_ce mem s net bytes sy ce now = ok (.Row i, after) →
      TcpTopRel mem laws config key after (l ++ es) (h ++ [.below (.Upward (.Transport proto dg))]) →
      (tcpHostForm config.receive_bytes key).At ((tcpHostForm config.receive_bytes key).clock l now) es →
      OnTime (tcpHostForm config.receive_bytes key) l es
        ((tcpHostForm config.receive_bytes key).clock l now)
        ((tcpHostForm config.receive_bytes key).clock l now) →
      ArriveObl mem laws config key s l h now (.Upward (.Transport proto dg)) := by
    intro i ce after es hce ht hrel hat htime
    have harr := TcpLayerTopCloseArriveUntaken.takes_arrive_of_take_with_ce
      mem s after now proto dg addr network datagram syns hce ht unicast
    exact ⟨.Done, after, harr, trivial,
      Or.inl ⟨es, hrel, hat, htime, (fun h => by cases h), (fun _ h => by cases h)⟩⟩
  cases marked
  case true =>
    have ce := readCe
    obtain ⟨i, after, es, take, post, atTime, onTime⟩ :=
      step proto dg src dst net bytes sy true s now rfl addr network datagram syns ce
        ⟨rfl, rfl⟩ (by simpa only [↓reduceIte, List.append_nil] using rel)
        (by simp only [↓reduceIte, List.append_nil]) target
    exact done ce (by simpa only [Tcp.take_with_ce, ↓reduceIte] using take)
      (by simpa only [↓reduceIte, List.append_nil] using post) atTime
      (by simpa only [↓reduceIte, List.append_nil] using onTime)
  case false =>
    have ce := readCe
    obtain ⟨_, _, rows, notBefore, _⟩ := rel.witness
    obtain ⟨base, baseObs, fold⟩ := TcpLayerTopDataTakeFast.take_route rows notBefore rel.host_queue
      net bytes sy now decoded decode
    let r := tcpHostForm config.receive_bytes key
    let t := r.clock l now
    let clockEvents : List (CallsEv Msg) := [.clockTick t]
    let effective := if now > s.clock then now else s.clock
    obtain ⟨clockRel, clockAt, clockOnTime⟩ :=
      TcpLayerTopDataArrivePrep.tcpTopRel_clock_step_core now [] (by simp [tookBelow])
        (by simp [tookAbove]) (by simp [ups]) (by simp [downs]) rel
    have baseRel : TcpTopRel mem laws config key base (l ++ clockEvents) h :=
      tcpTopRel_of_obsEq baseObs (by simpa only [List.append_nil] using clockRel)
    have baseTarget : TargetsRow mem base (.Upward (.Transport proto dg)) at_ row hasFin := by
      have sameRows : (if now > s.clock then { s with clock := now } else s).rows = s.rows := by
        split <;> rfl
      have sameCount : mem.fictionet_corelayerRowsSelf_RowsConnInst.count base.rows =
          mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows := by
        simpa only [sameRows] using baseObs.2.1
      have sameRow (j : Usize) : mem.fictionet_corelayerRowsSelf_RowsConnInst.row base.rows j =
          mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j := by
        simpa only [sameRows] using baseObs.2.2 j
      obtain ⟨p, d, a, z, n, bs, decoded, sy', hb, haddr, hnet, hbytes,
        hdecode, hsyns, hign, hfind, hslot, hfin⟩ := target
      refine ⟨p, d, a, z, n, bs, decoded, sy', hb, haddr, hnet, hbytes,
        hdecode, hsyns, hign, ?_, ?_, hfin⟩
      · exact TcpLayerTopDataTake.find_for_congr mem s base n _ _ sameCount sameRow _ hfind
      · simpa only [SlotSome, sameCount, sameRow] using hslot
    have effectiveTime : effective.val = t := by
      change effective.val = max now.val (r.latest l)
      rw [← rel.clock_inv.clock_eq]
      unfold effective
      split
      · rename_i earlier
        have h : s.clock.val < now.val := earlier
        omega
      · rename_i later
        have h : ¬ s.clock.val < now.val := later
        omega
    have baseClock : r.clock (l ++ clockEvents) effective = t := by
      have latestClock : r.latest (l ++ clockEvents) = t :=
        TcpLayerTopDataKept.latest_snoc_at
          (TcpLayerTopDataKept.latest_le_clock (receiveBytes := config.receive_bytes) (key := key) l now) rfl
      change max effective.val (r.latest (l ++ clockEvents)) = t
      rw [effectiveTime, latestClock, Nat.max_self]
    obtain ⟨i, after, es, take, post, atTime, onTime⟩ :=
      step proto dg src dst net bytes sy false base effective
        rfl addr network datagram syns ce ⟨baseObs, rfl⟩ baseRel baseClock baseTarget
    obtain ⟨folded, takeFolded, obs⟩ := fold (.Row i) after take
    refine done (es := clockEvents ++ es) ce
      (by simpa only [Tcp.take_with_ce, Bool.false_eq_true, ↓reduceIte] using takeFolded)
      (by simpa only [Bool.false_eq_true, ↓reduceIte, List.append_assoc, clockEvents, t, r] using
        tcpTopRel_of_obsEq obs post) ?_ ?_
    · intro event member at' time
      rcases List.mem_append.mp member with inClock | inStep
      · exact clockAt event inClock at' time
      · exact atTime event inStep at' time
    · intro recover
      simpa only [Bool.false_eq_true, ↓reduceIte, List.append_assoc, clockEvents, t, r] using
        onTime (clockOnTime recover)

/-- The selected-row transport bridge for open Phase 2 data. -/
theorem arrive_data_of_general_step {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {b : Bl}
    (rel : TcpTopRel mem laws config key s l h) (phase : IsPhase2Arrival mem s b)
    (step : ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
        src dst net bytes sy (ce : Bool) base effective at_ row,
      let r := tcpHostForm config.receive_bytes key
      let t := r.clock l now
      let prelude : List (CallsEv Msg) := if ce then [] else [.clockTick t]
      b = .Upward (.Transport proto dg) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
      network_of src dst = ok (some net) →
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
      syns_of dg = ok sy → ce_of net dg = ok ce →
      (if ce then base = s ∧ effective = now
       else TcpObsEq mem base (if now > s.clock then { s with clock := now } else s) ∧
         effective = (if now > s.clock then now else s.clock)) →
      TcpTopRel mem laws config key base (l ++ prelude) h →
      r.clock (l ++ prelude) effective = t →
      TargetsRow mem base b at_ row false → IsOpenDataState row.state →
      ∃ i after es, Tcp.take_general mem base net bytes sy ce effective = ok (.Row i, after) ∧
        TcpTopRel mem laws config key after ((l ++ prelude) ++ es) (h ++ [.below b]) ∧
        r.At t es ∧ OnTime r (l ++ prelude) es t t) :
    ArriveObl mem laws config key s l h now b := by
  obtain ⟨at_, row, target, state⟩ := phase
  refine arrive_selected_of_general_step rel target ?_
  intro proto dg src dst net bytes sy ce base effective _ _ _ transport addresses network
    datagram syns marked route baseRel clock target
  exact step proto dg src dst net bytes sy ce base effective at_ row transport addresses network
    datagram syns marked route baseRel clock target state

/-- Assemble the data phase from its arrival proof and the native host calls. -/
theorem phase_two_data {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    (arrive : ∀ {s l h} (now : U64) (b : Bl),
      TcpTopRel mem laws config key s l h →
      IsPhase2Arrival mem s b → ArriveObl mem laws config key s l h now b) :
    Phase2Data mem laws config key where
  arrive_data := arrive
  call_send := TcpLayerTopDataSend.call_send
  call_receive := TcpLayerTopDataRecv.call_receive

/-- A quiet same-ACK receive on the native CE-marked transport route.
The same-ACK observer premises are those of the native host step. -/
theorem arrive_data_quiet_same_ack_marked {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {b : Bl}
    {netR : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {sy : Syns}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs : ReceiveState} {arv : Arrival}
    {x : Rx} {inc' : Inc Msg} {l' : List (CallsEv Msg)}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l) (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (phase : IsPhase2Arrival mem s b)
    {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {src dst : fictionet_core.addresses.Address}
    (transport : b = .Upward (.Transport proto dg))
    (addresses : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (networkOf : network_of src dst = ok (some netR))
    (octets : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (syns : syns_of dg = ok sy)
    (marked : ce_of netR dg = ok true)
    (hdec : fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded))
    (hsg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy netR = ok false)
    (hfind : Tcp.find_for mem s netR decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_))
    (hslot : SlotSome mem s at_ c)
    (hest : c.state = .Established)
    (hnow : c.now.val = max now.val s.clock.val)
    (hquiet : ((c.timers.wake <= c.now) && (c.timers.wake < seq.FAR)) = false)
    (hfar : ((c.now = seq.FAR) && c.reopen.tw_at_far) = false)
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce' : Bool}
    -- the branch `arrive_open_with` takes (`route_general`, `route_same_ack_pure`)
    (hroute : ∀ ends, arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c decoded sg bytes ends true c.now =
        arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce')
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce' =
        ok (arrive.Reply.None, c'))
    -- the row's record
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
    -- the arrival: its segment is the one the decoder names
    (harv : arv.segment = takeSeg hdec)
    (hdisc : (discardsSyn arv ||
      (arv.segment.header.flags.syn && (TcpSegmentRfc.netOf netR).localGroup)) = false)
    (hce : ce' = true → arv.ce = true)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    -- the slice
    (hrfin : c.recv.fin = false)
    (hfin : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    (hurg : arv.segment.header.flags.urg = false)
    (hak : arv.segment.header.ack = UInt32.ofNat c.send.una.val)
    -- what the take path does not furnish
    (hce_back : arv.ce = true → c.agreed.ecn = .On → ce' = true)
    (hnet : network inc.pair = some (TcpSegmentRfc.netOf netR))
    (m : RecvMore) (hlocal : m.localAddress = (TcpSegmentRfc.netOf netR).localAddress)
    (hret : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (samp : Option UInt32)
    (hsamp : ∀ q sample, samp = some sample →
      tsOkNow inc.agreed inc.proto = true ∧
      acksNew inc.agreed inc.proto
        (openRx c c.now.val (tcpOcts bytes.val) arv .process (ce' && ecnOn c) q samp) = true ∧
      ∃ v ∈ arv.segment.tsValues, rxTsVal c arv.segment = some v.1 ∧
        sample = (tcpLocalConfigOf config.receive_bytes key).tsValue (TcpSegmentRfc.netOf netR)
          arv.segment.header.dstPort arv.segment.header.srcPort c.now.val - v.2)
    (hfits : arv.segment.header.dstPort = inc.pair.localSocket.port ∧
      arv.segment.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hfresh : (tcpHostForm config.receive_bytes key).Recoverable l
        ((tcpHostForm config.receive_bytes key).clock l now) →
      ∀ idx r, inc.proto[idx]? = some (.received r) →
        needsAck inc.agreed (inc.proto.take idx) r = true →
        r.t + ackDelayMs ≤ (tcpHostForm config.receive_bytes key).clock l now →
        ∃ k tx, idx < k ∧ k < inc.proto.length ∧ inc.proto[k]? = some (.sent tx) ∧
          tx.t < r.t + ackDelayMs ∧ acksRx inc.agreed (inc.proto.take idx) r tx = true)
    -- the arrival starts no fast retransmit; its reaction is `quietReaction`
    (hquietc : ¬ (sg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
      TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window))
    (reduced : Bool)
    (hstep : ∀ q (optUrg : Option Nat),
      TcpLayerTopDataGeneralGoReact.ReactionStep config.receive_bytes key (TcpSegmentRfc.netOf netR)
        inc.agreed inc.start.isReopened
        (entries inc.log ++
          Entry.received (openRx c c.now.val (tcpOcts bytes.val) arv .process (ce' && ecnOn c) q samp) m ::
          TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report c.now.val (.urgent n)))
        (TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' c.now.val reduced))
    -- the record's new last log
    (hx : x = openRx c c.now.val (tcpOcts bytes.val) arv .process (ce' && ecnOn c)
        (boardSeqs (boardOf ((runsLaw laws).view c'.recv.early.rows) c'.recv.early.len)) samp)
    (hinc' : inc' = procInc inc (Entry.received x m :: TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' c.now.val reduced))
    (hl' : l' = l ++ procEv (slotRecordId at_ c) inc.pair x m ::
      (TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' c.now.val reduced).map (TcpLayerTopDataGeneralGoReact.reactCall (slotRecordId at_ c)))
    (hb : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)))
    (hlatch : TcpLayerTopDataGeneralGoSameAckCong.quietReaction c c' c.now.val reduced ≠ [] →
      3 ≤ dupAcks inc.agreed (entries inc.log ++ [Entry.received x m]) →
      c.congestion.recovery = .Fast)
    -- the fields of the processed row not proved here, one by one
    (hecn : Fld.ecn_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc')
    (howed : Fld.owed_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc')
    (halive : Fld.alive_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc')
    (hretrans : Fld.retrans_sync.holds (bufLaw laws) (runsLaw laws) l'
      (slotRecordId at_ c') c' inc')
    (hrtimer_armed : c.timers.retransmit = seq.FAR → c.send.una.val < c.send.max.val →
      ∀ t0 r0, lastSend tcpEndpointConfig.rto inc.agreed (entries inc.log)
          (UInt32.ofNat c.send.una.val) = some (t0, r0) →
        (t0 : Rat) + r0 ≤
          ((core.num.U64.saturating_add c.now (TcpLayerTopCloseSpec.connRtoU64 c)).val : Rat)) :
    ArriveObl mem laws config key s l h now b := by
  refine arrive_data_of_general_step hrel phase ?_
  intro proto' dg' src' dst' net' bytes' sy' ce base effective _ _ r t prelude transport'
    addresses' networkOf' octets' syns' marked' route _ _ _ _
  have same : dg = dg' := by
    have eq := transport.symm.trans transport'
    cases eq
    rfl
  subst dg'
  rw [addresses] at addresses'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj addresses')
  rw [networkOf] at networkOf'
  obtain rfl := Option.some.inj (TcpLayerArrive.ok_inj networkOf')
  rw [octets] at octets'
  obtain rfl := TcpLayerArrive.ok_inj octets'
  rw [syns] at syns'
  obtain rfl := TcpLayerArrive.ok_inj syns'
  rw [marked] at marked'
  obtain rfl := TcpLayerArrive.ok_inj marked'
  change base = s ∧ effective = now at route
  obtain ⟨rfl, rfl⟩ := route
  obtain ⟨rows', take, _, related, atTime, onTime, _⟩ :=
    TcpLayerTopDataGeneralGoSameAckReact.take_general_go_same_ack_quiet
      hrel hR hRows hNB hDue hdec hsg hign hfind hslot hest hnow hquiet hfar hroute hgo hrun
      hcs_nm hmatch0 env harv hdisc hce hrst hsyn hack hrfin hfin hverd hurg hak hce_back hnet
      m hlocal hret samp hsamp hfits hfresh hquietc reduced hstep hx hinc' hl' hb hlatch
      hecn howed halive hretrans hrtimer_armed
  exact ⟨at_, _, _, take, by simpa only [prelude, ↓reduceIte, List.append_nil] using related,
    atTime, by simpa only [prelude, ↓reduceIte, List.append_nil, t, r] using onTime⟩

#print axioms arrive_data_quiet_same_ack_marked

#print axioms arrive_data_of_general_step
#print axioms phase_two_data

#print axioms arrive_selected_of_general_step

end TcpLayerTopDataPhase
