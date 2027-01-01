import LinkLayer.Effect.AskedBy
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Lemmas.Arp.Emit
import LinkLayer.Lemmas.Arp.Ring

/-! # A frame that asks for an answer of the link's own

`asks_of_asked_by`, `asks_of_solicitation`: the two kinds of frame that the link leaves while its queue is full ask for an
answer (`State.Asks`). `noPlaceFor`: a full queue has no place for that answer, as the rules count it. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState

set_option autoImplicit false

namespace LinkLayerAsks

variable {lm : _root_.Link.Calls.LinkMemory} {c : _root_.Link.Calls.Config} {s : lm.State} {q q' : _root_.Link.Calls.State}
  {b : _root_.Link.Bytes} {f : _root_.Link.Eth.Frame}

/-- An ARP packet that the link takes for a request to itself. -/
theorem asks_of_asked_by (inv : StateInv c s q) {p : Slice U8} (receives : _root_.Link.Eth.Receives b (.ok f))
    (untagged : f.NoVlan) (typed : f.payload = .typed _root_.Link.Eth.etherTypeArp (p.val.map _root_.Link.ofWire))
    (asked : Link.asked_by lm.mem s p = ok true) : q.Asks (.frame b) := by
  obtain ⟨d, target, decode, request, length, read, ours⟩ := LinkEffect.asked_by_iff.mp asked
  obtain ⟨packet, -, -, -, -, -, -, -, inside, size, -⟩ := LinkLayerArp.arp_decode_spans p d decode
  rw [length] at inside size
  obtain ⟨target', read', octets⟩ := LinkLayerArp.be32_spec p d.target_protocol.start inside
  obtain rfl := Library.ok_inj (read.symm.trans read')
  have own := LinkLayerArp.ours_spec s target inv.addrs4_len
  rw [ours, ok.injEq, eq_comm, decide_eq_true_iff, ← LinkLayerArp.ours_iff_mem_addrs4 inv] at own
  have arp : _root_.Link.Arp.ofFrame f = some (_root_.Link.Arp.decode (p.val.map _root_.Link.ofWire)) := by
    simp [_root_.Link.Arp.ofFrame, _root_.Link.Eth.Frame.client, untagged, typed]
  rw [packet] at arp
  refine .inl ⟨f, _, receives, arp, congrArg UScalar.val request, List.mem_map.mpr ⟨_, own, ?_⟩⟩
  rw [octets, size]; rfl

/-- A Solicitation for an address that is assigned. -/
theorem asks_of_solicitation {ip : _root_.Link.Nd.IpFields} {icmp : _root_.Link.Bytes} {rx : _root_.Link.Nd.Receiver}
    {target : _root_.Link.Nd.Ip6} {os : List _root_.Link.Nd.Option'} (carries : _root_.Link.Calls.CarriesNd b f ip icmp)
    (receives : _root_.Link.Nd.ReceivesConfiguredFor true rx ip icmp (.accept (.ns target) os))
    (assigned : q.nd.assigned target = true) : q.Asks (.frame b) := by
  obtain ⟨-, receives⟩ := receives
  split at receives
  · simp at receives
  · obtain ⟨-, no⟩ | ⟨m, ⟨-, k, kind, -, -, fields⟩, ⟨_, -, out⟩ | ⟨-, no⟩⟩ := receives
    · cases no
    · have decoded : m.body = _root_.Link.Nd.bodyOf k icmp := by
        unfold _root_.Link.Nd.decodeFields at fields
        split at fields
        · cases fields
        · split at fields <;> cases fields
          rfl
      have body := (_root_.Link.Nd.Outcome.accept.inj out).1.trans decoded
      cases k <;> cases body
      exact .inr ⟨f, ip, icmp, carries, kind, assigned⟩
    · cases no

/-- The rules have an address assigned when its row is. -/
theorem assigned_of_row (inv : StateInv c s q) {o : nd.Own} (row : o ∈ s.nd.own.val.take s.nd.own_len.val)
    (assigned : o.state = .Assigned) : q.nd.assigned (ip6Of o.address) = true := by
  rw [_root_.Link.Calls.NdState.assigned, inv.own_eq]
  exact List.any_eq_true.mpr ⟨_, List.mem_filterMap.mpr ⟨o, row, by rw [assigned]⟩, by simp⟩

/-- What a frame asks is read off the link's own addresses. -/
theorem asks_same (asks : q.Asks (.frame b)) (inv : StateInv c s q) (inv' : StateInv c s q') : q'.Asks (.frame b) := by
  have own : q.nd.own = q'.nd.own := inv.own_eq.trans inv'.own_eq.symm
  refine asks.imp (fun ⟨f, p, receives, arp, request, mine⟩ => ⟨f, p, receives, arp, request,
    ((inv.addrs4_perm.trans inv'.addrs4_perm.symm).map Prod.snd).mem_iff.mp mine⟩) ?_
  simpa only [_root_.Link.Calls.NdState.assigned, own] using id

/-- Each frame that waits in the queue is an answer owed. -/
theorem noPlaceFor (inv : StateInv c s q) (asks : q.Asks (.frame b)) : q.NoPlaceFor s.owed_len.val (.frame b) := by
  refine ⟨?_, asks⟩
  obtain ⟨dropped, live, same, -, solicited⟩ := inv.owed_nd_rel
  have split (ring : List Owed) : ring.length = (owedArps ring).length + (owedNds ring).length := by
    induction ring with
    | nil => rfl
    | cons o _ ih => cases o <;> simp [owedArps, owedNds] at ih ⊢ <;> omega
  have all := split (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)
  rw [inv.owed_arp_rel.length_eq, solicited.length_eq] at all
  simp only [ringElems, List.length_map, List.length_range] at all
  rw [same.length_eq, List.length_append]
  omega

end LinkLayerAsks
