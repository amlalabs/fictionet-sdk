import RfcFormTcpHeldActiveOpen
import RfcFormTcpSettle.Form
import TcpLayer.Lemmas.Close.Abort.Records.PathLimitGe32OfRoom
import TcpLayer.Top.Calls.AloneOver
import TcpLayer.Top.Calls.FirstCame
import TcpLayer.Top.Calls.ResetEnds
import TcpLayer.Top.Calls.SegmentOnRecord

/-! # The `<SYN,ACK>` that acknowledges the SYN of an active OPEN is processed

"If the ACK is acceptable ... the SYN bit is on ... change the connection state to ESTABLISHED" (RFC 9293 3.10.7.3).
`answer_processed`: nothing else can become of it while the path has room for an octet. `answer_heard`: the path has room
(`OnlyLogged.path_carries`), so the first segment on the record is the answer to the SYN (`IsAnswer`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.HostCalls.Uniq
open TcpLayerTopInv TcpLayerTopJoin

set_option autoImplicit false

namespace TcpTop

theorem answer_processed {net : Network} {cfg : LocalConfig} {a : Agreed} {p : List Event} {x : Rx} {iss : UInt32}
    (events : ∀ pe ∈ withPrefix p, EventOk net cfg a pe) (recv : RecvOk net cfg a p x) (waits : phase a p = .synSent)
    (selected : (sndState a p).iss = some iss) (flags : x.seg.header.flags = .ofNat 18)
    (acks : x.seg.header.ack = iss + 1) (plain : x.seg.tsValues = []) (enters : discardsSyn x.arrival = false)
    (unicast : net.localGroup = false) (room : 20 < pathLimit (cfg.pathVersion net.version) p) :
    x.d.action = .process := by
  obtain ⟨_, same, -, positive, upper⟩ := SendStream.synSentFlight_of_eventOk events waits
  cases selected.symm.trans same
  obtain ⟨low, high⟩ := acceptable_of_flight positive upper
  have rst : x.seg.header.flags.rst = false := by rw [flags]; rfl
  have syn : x.seg.header.flags.syn = true := by rw [flags]; rfl
  have fits : noSendRoom (pathLimit (cfg.pathVersion net.version) p) (tsUsedWith (ourTsOffered p) x.seg) x.seg = false :=
    noSendRoom_false _ _ _ (by simpa [tsUsedWith, plain, synHdrSize] using room)
  have action := recv.action
  simp only [enters, unicast, Bool.and_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at action
  simpa [ActionOk, waits, no_echo plain, rst, syn, acks, selected, low, high, fits] using action

variable {receiveBytes : Usize} {mtu : U32} {key : Std.Array U8 32#usize} {log : List (HostEv Msg)}
  {cs : Nat → List (Inc Msg)} {cookies : Option Cookie.Tag} {nm : Nat}

/-- What IP says of the two addresses of a segment that it hands up: a segment to a group is one to a broadcast address, and
one over IPv6 came from a device that carries IPv6. -/
theorem told_of_addresses {u : fictionet_interface_datagrams.Up
      (fictionet_interface_datagrams.Datagram (Slice U8)) (fictionet_interface_datagrams.Errored (Slice U8))}
    {src dst : Address} {s : SegmentIn} (evidence : tcpArrivalEvidence mtu u)
    (reads : ∀ done, tcpReadingWithSettle.below done (.record u) = .host (.segment src dst s)) {net : Network}
    {here there : UInt16} (over : network ⟨⟨dst, here⟩, ⟨src, there⟩⟩ = some net) :
    (net.localGroup = true → s.facts.broadcastDestination = true) ∧ (net.version = .v6 → tcpV6Device mtu) := by
  have is := reads []
  cases u with
  | ProbeDue => cases is
  | Upward d =>
    cases d with
    | Error => cases is
    | Transport _ dg =>
      cases CallsBelow.host.inj is
      cases ends : dg.endpoints <;> simp only [tcpDgSource, tcpDgDestination, network, ends] at over <;> cases over <;>
        simp_all [tcpArrivalEvidence, tcpDgNetwork, Network.version]

theorem answer_heard (reads : HostReads (tcpLocalConfigOf receiveBytes mtu) key 0 tcpEndpointConfig log cs cookies)
    (logged : OnlyLogged log) (range : mtu = 0#u32 ∨ (68 ≤ mtu.val ∧ mtu.val ≤ 65535))
    (openFirst : OpenFirst (subLog nm log)) (clean : AllListenStartClean (cs nm))
    {pair : Option (Lookup.Pair Address)} {t : Nat} {here : Address} {port : UInt16} {remote : Lookup.Socket Address}
    {b : Bool} {route : Option (List Nat)}
    (opened : ⟨pair, some (.active port remote), .entry (.user t (.openActive (some here) b route))⟩ ∈ subLog nm log)
    (notRebuilt : ∀ x ∈ subLog nm log, ∀ e, x.ev ≠ .rebuilt e) {n : Nat} {x : Tagged Msg} {r : Rx} {m : RecvMore}
    (place : (subLog nm log)[n]? = some x) (came : x.ev = .entry (.received r m))
    (unheard : ∀ x ∈ (subLog nm log).take n, ∀ r m, x.ev ≠ .entry (.received r m))
    {y : Tagged Msg} {tx : Tx} {more : SendMore} (went : y ∈ (subLog nm log).take n)
    (sent : y.ev = .entry (.sent tx more)) (syn : tx.seg.header.flags.syn = true)
    {u : fictionet_interface_datagrams.Up
      (fictionet_interface_datagrams.Datagram (Slice U8)) (fictionet_interface_datagrams.Errored (Slice U8))}
    {src dst : Address} (evidence : tcpArrivalEvidence mtu u)
    (below : ∀ done, tcpReadingWithSettle.below done (.record u) = .host (.segment src dst (r.input m)))
    (took : .segment src dst (r.input m) ∈ x.below nm) (enters : Enters src (r.input m))
    (bare : optionArea r.bytes = []) (flags : (parseHeader r.bytes).flags = .ofNat 18)
    (acks : (parseHeader r.bytes).ack = tx.seg.header.seq + 1) : IsAnswer r := by
  have record := reads.1 nm (mem_names_of_conn_mem (mem_subLog opened))
  obtain ⟨c, net, q, first, carried, over, tag, proto, events, recv, waits, selected⟩ :=
    first_came reads openFirst clean opened notRebuilt place came unheard went sent syn
  obtain ⟨_, isPair, rfl, rfl, -⟩ := took_segment took
  obtain rfl := tag.1 _ isPair
  obtain ⟨group, v6⟩ := told_of_addresses evidence below over
  have header : r.seg.header = parseHeader r.bytes := recv.1.2.2.2.2.2.1
  have admitted := enters r.arrival header rfl rfl (.inl rfl)
  simp only [Lookup.discardsIngress, Bool.or_eq_false_iff] at admitted
  have room := TcpLayerTopCloseAbort.pathLimit_ge_32_of_room (deviceMtu := mtu) receiveBytes key net
    (protoOf ((subLog nm log).take n))
    (TcpLayerTopCloseAbort.tcpDeviceMms_ge_32_of_range _ range fun is => (v6 is).imp id (by omega)) fun e inside t limit is => by
      obtain ⟨en, among, read⟩ := List.mem_filterMap.mp inside
      have onRecord : ∃ y ∈ subLog nm log, y.ev = .entry (.wire e) := by
        obtain rfl : en = .wire e := by
          cases en with
          | wire => exact congrArg _ (Option.some.inj read)
          | user _ call => cases call <;> rcases is with rfl | rfl <;> cases read
          | _ => rcases is with rfl | rfl <;> cases read
        have logged := entry_mem (by simp) (fun rebuilt => by
          obtain ⟨w, there, is⟩ := List.mem_map.mp rebuilt
          exact notRebuilt w (List.mem_of_mem_take there) _ is) among
        obtain ⟨w, there, is⟩ := List.mem_map.mp logged
        exact ⟨w, List.mem_of_mem_take there, is⟩
      obtain ⟨w, there, ev⟩ := onRecord
      rcases is with rfl | rfl
      · exact (by decide : 32 ≤ 48).trans (logged.path_carries nm w t limit (mem_subLog there) ev)
      · exact (logged.no_path_confirmed nm w t limit (mem_subLog there) ev).elim
  have flags : r.seg.header.flags = .ofNat 18 := by rw [header, flags]
  have processed := answer_processed events recv waits selected flags (by rw [header, acks]) (no_timestamps recv.1 bare)
    admitted.2 (Bool.eq_false_iff.mpr fun is => Bool.false_ne_true (admitted.1.symm.trans (group is))) (by omega)
  have syn : r.seg.isSyn = true := by simp [Segment.isSyn, flags]; rfl
  have none_ : peerSyn (protoOf ((subLog nm log).take n)) = none := by
    unfold phase at waits
    split at waits <;> [cases waits; (split at waits <;> [cases waits; simp_all])]
  obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp opened
  have passiveFirst := passiveFirst_of_hostRules reads.2 nm
  obtain rfl := open_index_zero record openFirst passiveFirst at_ rfl
  exact ⟨syn, processed, by rw [flags]; rfl, start_rx_active_of_active record openFirst passiveFirst at_ rfl first
    (by rw [(first_of_recReads record first).1]; rfl) _ r q proto none_ syn processed⟩

#print axioms answer_heard

end TcpTop
