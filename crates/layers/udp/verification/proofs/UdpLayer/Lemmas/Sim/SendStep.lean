import UdpLayer.Effect.Send
import UdpLayer.Inv.SocketWaits
import UdpLayer.Lemmas.Rfc.OtherAddr
import UdpLayer.Lemmas.Sim.Answer
import UdpLayer.Lemmas.Sim.SendBuffer
import UdpLayer.Record.Clause.Host
import UdpLayer.Record.Clause.Proto
import UdpLayer.Top.LayerFacts

/-! # The event a send is

`SendStep`: a send is one event of `rfc/udp` for the request. It is refused and changes no socket (`SendStep.refused`),
or its datagram is taken into the queue of one socket (`SendStep.taken`). -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpLayerTop UdpQueue
open fictionet_interface_datagrams (Leading Options4)
open Machines Machines.Calls
open fictionet_interface_datagrams_with_ports (SendRequest)

set_option autoImplicit false

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- The rows read after sending, with the exact slot the native scan chose. The
datagram queued there waits for nothing. -/
def SendQueueUpdate {c : Cfg} (s next : Udp X M P R AD) (before after : Udp.Host.Run)
    (history : List Up') (n : Usize)
    (g : Nat → List Udp.Host.Taken)
    (event : Udp.Host.Ev Msg) : Prop :=
  match event with
  | .take _ request source slot =>
    ∃ (i : Usize) (sock : Socket M P) (tx : Queue M P), i.val = slot ∧ i.val < n.val ∧
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some sock) ∧
      (∀ j, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row next.rows j =
        if j = i then ok (some { sock with tx }) else
          mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows j) ∧
      (∀ packets packet, packet.resolution = .ready → SocketWaits mem sock.tx packets →
        SocketWaits mem tx (packets ++ [packet])) ∧
      RowsWithSends mem c next after history n
        (fun j => if j = i.val then g j ++ [⟨request, source, slot, false⟩] else g j)
  | .step .. => after = before ∧ ∀ i,
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row next.rows i =
        mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i
  | _ => False

/-- What a send is, answered with `x` in state `s'`: one event of `rfc/udp` for the request, `Sim` after it, and the
send queues it leaves (`SendQueueUpdate`). -/
def SendStep (facts : Udp.Host.Facts) (c : Cfg) (s : Udp X M P R AD) (q : Udp.Host.Run) (ups : List Up') (n : Usize)
    (g : Nat → List Udp.Host.Taken) (req : SendRequest (Slice U8)) (out : Slice U8)
    (x : Option (fictionet_interface_datagrams_with_ports.FromUdp Usize Usize Msg)) (s' : Udp X M P R AD) : Prop :=
  ∃ ev q', CallStep mem facts q (.send (sendOf req)) x out c s' ups n ev q' ∧
    SendQueueUpdate mem (c := c) s s' q q' (ups ++ [.answer (x, out)]) n g ev

variable {mem} {facts : Udp.Host.Facts} {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'} {n : Usize}
  {g : Nat → List Udp.Host.Taken} {req : SendRequest (Slice U8)} {out : Slice U8}

/-- A send that `rfc/udp` may refuse for `told`. -/
theorem SendStep.refused (rules : LayerFactsOf c facts) {s' : Udp X M P R AD}
    {told : fictionet_interface_datagrams_with_ports.SendRefusal}
    (allowed : Udp.Host.RefusalAllowed (refusalFacts c q req) (sendOf req) (udpSendRefusalOf told))
    (same_ : ∀ i, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s'.rows i =
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i) (sim : Sim mem c s' q ups n) :
    SendStep mem facts c s q ups n g req out (some (.Sent (.Refused told))) s' :=
  ⟨.step (.send (refusalFacts c q req) (sendOf req)) (.send (.refused (udpSendRefusalOf told))), q,
    { factual := by rw [Udp.Host.Ev.Factual, rules.send_facts]
      step := Udp.Host.runStep_step_iff.mpr
        { send_error_room := nofun, unreachable := nofun, not_bound := nofun, step := ⟨allowed, rfl⟩
          sending := (Udp.Host.sending_after_eq_self (fun _ h => by cases h) _).symm, errors := rfl
          ephemeral_binds := rfl, sockets := rfl }
      below := rfl, above := rfl, up := .cons rfl .nil, down := rfl
      sim := sim_ups sim fun _ => handlePort_append .. }, rfl, same_⟩

/-- `rfc/udp` allows a send that fits, from a source it accepts, with the checksum computed. -/
theorem send_allowed {ports boots : List Udp.Host.ReceivePort} {r : Udp.Host.SendRequest} {source : Udp.Host.Address}
    {addrs : Udp.IpAddrs} (between : Udp.Host.ipAddrs source r.destination = some addrs)
    (chosen : Udp.Host.sendSource (sendFactsOf c ports boots r) r = some source)
    (accepted : Udp.Host.SourceOk (sendFactsOf c ports boots r) source r.destination)
    (fits : Udp.Host.SendFits (sendFactsOf c ports boots r) r) :
    ∃ o, Udp.Host.SendAllowed (sendFactsOf c ports boots r) r (.sent o (some source)) := by
  have datagram := UdpClause.datagramFits_iff.mp (UdpClause.sendFits_iff.mp fits).datagram
  have summed : (Udp.Host.sendCtx (sendFactsOf c ports boots r) r addrs).checksumAddrs =
      Udp.sourceRouted addrs (Udp.Host.optionOctets r) := by cases addrs <;> rfl
  refine ⟨{ ipv6 := !r.destination.isV4, source := source.octets, destination := r.destination.octets
            protocol := Udp.protocolNumber.toNat, tos := Udp.Host.sendTos r.tos, hopLimit := r.ttl.map UInt8.toNat
            dfMode := r.dfMode
            initializing := Udp.Host.InitializationSend (sendFactsOf c ports boots r) source r.destination
            options := Udp.Host.optionOctets r, receiverLimit := r.receiverLimit
            payload := Udp.layout ⟨r.srcPort, r.dstPort, r.data⟩ (Udp.transmittedChecksum (Udp.computedChecksum
              (Udp.sourceRouted addrs (Udp.Host.optionOctets r)) (Udp.layout ⟨r.srcPort, r.dstPort, r.data⟩ 0))) },
    UdpClause.sent_allowed_iff.mpr ⟨source,
      { addressed := ⟨rfl, rfl, rfl⟩, protocol := rfl, options := rfl, hop_limit := rfl, tos := rfl, df_mode := rfl
        initializing := rfl, receiver_limit := rfl, source := chosen
        reported_eq := fun _ is => (Option.some.inj is).symm, source_ok := accepted, owns_port := rfl, fits
        encoded := ⟨addrs, between, UdpClause.encodes_iff.mpr ⟨_,
          { src_port := datagram.src_port, dst_port := datagram.dst_port, length := datagram.length
            octets := rfl, checksum := .inl (by rw [summed]) }⟩⟩ }⟩⟩

/-- The TOS a send carries. -/
private theorem tosOf_val : (UdpEffect.tosOf req).val = Udp.Host.sendTos (sendOf req).tos := by
  cases asked : req.tos <;> simp [UdpEffect.tosOf, asked, sendOf, Udp.Host.sendTos]

/-- The entry a send queues, whose octets are its options and its data, stands for the send. -/
private theorem SendOf.queued (cfg : CfgOk c) {count : Leading} {front unit : Slice U8} (is : SendUnit req count front unit)
    {pay : List U8} {source : fictionet_core.addresses.Address} {check : SourceCheck}
    {at_ : Usize} {slot : Nat} {ports boots : List Udp.Host.ReceivePort}
    (reads : octetsOf pay (UdpBuild.queueMeta source req.destination req.dst_port at_ (Slice.len unit)
      (UdpEffect.sendEntry req check count)) = unit.val)
    (chosen : Udp.Host.sendSource (sendFactsOf c ports boots (sendOf req)) (sendOf req) = some (toAddress source))
    {addrs : Udp.IpAddrs} (between : SameIp source req.destination addrs)
    (how : (check = .Held ∧ toAddress source ∈ hostAddressesOf c) ∨
      (check = .Unspecified ∧ ∀ m : Meta, m.local = source → m.remote = req.destination →
        BootSource c m (sendOf req) .Unspecified)) :
    SendOf c pay (UdpBuild.queueMeta source req.destination req.dst_port at_ (Slice.len unit)
      (UdpEffect.sendEntry req check count)) ⟨sendOf req, some (toAddress source), slot, false⟩ where
  outbound := by
    refine ⟨⟨req.src_port, check, UdpEffect.tosOf req, req.ttl, UdpBuild.explicitDfMode req.dont_fragment, count⟩,
      { entry := rfl, src_port := rfl, tos := tosOf_val, ttl := ?_, df := by simp [sendOf, UdpBuild.explicitDfMode]
        options := by rw [← is.octets, octs_length]; exact is.counted
        source := ?_ }⟩
    · cases asked : req.ttl <;> simp [asked, sendOf]
    · rcases how with ⟨rfl, host⟩ | ⟨rfl, boot⟩
      · refine .named nofun nofun (namedSource_of_host cfg host) (fun _ => host) ?_ rfl
        unfold Udp.Host.sendSource at chosen
        split at chosen
        · next from_ => exact .inr (from_.trans chosen)
        · next from_ => exact .inl from_
      · exact .boot (boot _ rfl rfl) rfl
  sameFamily := same_family_of_sameIp between
  destination := rfl
  dst_port := rfl
  data := by rw [reads, is.whole]; exact (List.map_append ..).trans (congrArg (· ++ _) is.octets)
  options_fit := by simpa [sendOf] using is.short
  no_limit := rfl
  fits := is.allowed
  ended := revokedEntry_false rfl (by rcases how with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> nofun)

/-- It may go as it stands. -/
private theorem FixedSend.queued {count : Leading} {source : fictionet_core.addresses.Address} {check : SourceCheck}
    {at_ length : Usize} {slot : Nat} {ports boots : List Udp.Host.ReceivePort}
    (chosen : Udp.Host.sendSource (sendFactsOf c ports boots (sendOf req)) (sendOf req) = some (toAddress source))
    (how : (check = .Held ∧ toAddress source ∈ hostAddressesOf c) ∨ check = .Unspecified) :
    FixedSend c (UdpBuild.queueMeta source req.destination req.dst_port at_ length (UdpEffect.sendEntry req check count))
      ⟨sendOf req, some (toAddress source), slot, false⟩ where
  reported := rfl
  source := chosen
  own := by
    rcases how with ⟨rfl, host⟩ | rfl
    · exact .inr ⟨host, .inl rfl⟩
    · exact .inl rfl

/-- **A datagram taken** into the queue of the socket at `j`. -/
theorem SendStep.taken (rules : LayerFactsOf c facts)
    (metas : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (payloads : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (laws : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) (sim : Sim mem c s q ups n)
    (view : RowsWithSends mem c s q ups n g) {source : fictionet_core.addresses.Address} {check : SourceCheck}
    {options : Options4} {count : Leading} {front unit : Slice U8} (is : SendUnit req count front unit)
    {from_ j : Usize} {after : R} {sock : Socket M P} {tx : Queue M P}
    (at_ : QueuedAt mem req.destination source req.dst_port (UdpEffect.sendEntry req check count) front req.data n from_
      s.rows after j sock tx)
    (counted : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count after = ok n)
    (fits : Udp.Host.SendFits (sendFactsOf c q.host.ports q.host.bootstrap (sendOf req)) (sendOf req))
    (chosen : Udp.Host.sendSource (sendFactsOf c q.host.ports q.host.bootstrap (sendOf req)) (sendOf req) =
      some (toAddress source))
    {addrs : Udp.IpAddrs} (between : SameIp source req.destination addrs)
    (accepted : Udp.Host.SourceOk (sendFactsOf c q.host.ports q.host.bootstrap (sendOf req)) (toAddress source)
      (sendOf req).destination)
    (how : (check = .Held ∧ toAddress source ∈ hostAddressesOf c) ∨
      (check = .Unspecified ∧ ∀ m : Meta, m.local = source → m.remote = req.destination →
        BootSource c m (sendOf req) .Unspecified))
    (initializing : Bool) :
    SendStep mem facts c s q ups n g req out (some (UdpEffect.sentFrom req source options initializing))
      { s with rows := after } := by
  obtain ⟨es, met, pay, was⟩ := (view.1 j sock at_.lt at_.row).tx
  obtain ⟨queued, tx', push⟩ := push_tx_view _ _ _ _ metas payloads was.view source
    req.destination req.dst_port (UdpEffect.sendEntry req check count) is.whole
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (at_.push.symm.trans push.call)
  obtain ⟨offset, gap, met', pay', new⟩ := push.queued rfl
  have holds : q.sockets.Holds j.val (Udp.Host.paddedOptionLen (sendOf req).destination.isV4
      (sendOf req).options.length + (sendOf req).data.length) := by
    rw [← is.length]
    obtain ⟨memory, there, socket⟩ := sim.sockets.socket at_.row
    obtain ⟨_, _, metas, octets, length, none_⟩ := socket.tx
    obtain rfl := Library.ok_inj (was.view.hmeta.symm.trans metas)
    obtain rfl := Library.ok_inj (was.view.hpay.symm.trans octets)
    obtain ⟨_, metas', places⟩ := push.places _ metas
    obtain rfl := Library.ok_inj (new.view.hmeta.symm.trans metas')
    have some_ := new.view.entries (by simp)
    refine ⟨memory, there, fun empty => by have := none_.mpr empty; omega, ?_⟩
    have run := congrArg List.length new.reads
    simp only [octetsOf, List.length_take, List.length_drop] at run
    have := new.pay_len
    simp only [← length, Slice.length] at this ⊢
    omega
  have same_ : SameButSends mem { sock with tx } sock := ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, push_sizes metas payloads _ at_.push⟩
  have shape : (fun i => if i = j.val then g i ++ [⟨sendOf req, some (toAddress source), j.val, false⟩] else g i) =
      fun i => if i = j.val then g j.val ++ [⟨sendOf req, some (toAddress source), j.val, false⟩] else g i :=
    funext fun i => by split <;> simp_all
  have next := sends_replaced view at_.lt at_.row at_.rows same_
    (left := g j.val ++ [⟨sendOf req, some (toAddress source), j.val, false⟩])
    ⟨_, met', pay', new.view, sends_moved was.sends new.keeps (.queued sim.config.cfg_ok is new.reads chosen between how),
      fixed_moved was.fixed (.queued chosen (how.imp_right And.left))⟩
    (by simpa [or_imp, forall_and] using (view.1 j sock at_.lt at_.row).slot)
    (shape ▸ (perm_flatMap_set g n.val j.val ⟨sendOf req, some (toAddress source), j.val, false⟩ at_.lt).trans
      (view.2.2.append_right _))
  have after_ := sim_sockets laws sim (turn := s.turn) (chosen := s.chosen) (error_at := s.send_error_at)
    (sent := q.host.sent) (.replaced laws (fun sock => ⟨.refl sock, rfl, .refl _⟩) (counted.trans sim.count.symm) at_.row at_.rows same_)
    next (sim.waits.replaced at_.row at_.rows id) sim.errs sim.sentBound
  have sentUp : SentUp (UdpBuild.ipSend source req.destination PROTOCOL (UdpEffect.tosOf req) req.ttl
      (UdpBuild.explicitDfMode req.dont_fragment) options () (initializing := initializing)) (some source)
      (.taken (sendOf req) (some (toAddress source)) j.val) (sendOf req) j.val := by
    refine { taken := rfl, destination := rfl, tos := tosOf_val, ttl := ?_, df_mode := by simp [sendOf, UdpBuild.explicitDfMode] }
    cases asked : req.ttl <;> simp [asked, sendOf]
  exact ⟨.take (sendFactsOf c q.host.ports q.host.bootstrap (sendOf req)) (sendOf req) (some (toAddress source)) j.val,
    { q with sending := q.sending ++ [⟨sendOf req, some (toAddress source), j.val, false⟩] },
    { factual := by rw [Udp.Host.Ev.Factual, rules.send_facts]
      step := Udp.Host.runStep_take_iff.mpr
        { allowed := send_allowed between.ipAddrs chosen accepted fits, holds, host := rfl, sending := rfl, errors := rfl
          ephemeral_binds := rfl, sockets := rfl }
      below := rfl, above := rfl, up := .cons ⟨sendOf req, j.val, sentUp⟩ .nil, down := rfl
      sim := sim_ups after_ fun _ => handlePort_append .. },
    j, sock, tx, rfl, at_.lt, at_.row, at_.rows, fun _ _ fresh waits => waits.queued was.view new fresh,
    shape ▸ next.congr rfl rfl fun _ => handlePort_append ..⟩

end UdpLayerSim
