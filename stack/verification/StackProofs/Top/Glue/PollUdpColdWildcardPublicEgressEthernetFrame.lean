import StackProofs.Top.Glue.PollDeviceGrantLengths
import StackProofs.Top.Glue.PollUdpRetainedSourceHead
import StackProofs.Top.Glue.PollUdpSentOperationLeaves
import LayerJoin.ChainIngress
import LinkLayer.Lemmas.StationSend.Lookup

/-! # The octets native `emit_udp_eth` writes

A read-back of one native run on a buffer with room for the frame. It says
which part of the buffer UDP, IP and Link each got, and what is left in the
whole buffer afterwards, padding and unused room included. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_link
open StackDriven.Prepare (ipLayer)
open StackEffect.Tx (ipMem linkMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {UM U P Rows Addr : Type}

/-- The slices one Ethernet UDP emission passes between the layers. -/
structure EthernetUdpSlices where
  /-- What UDP was given, and what it left there. -/
  body : Slice U8
  wire : Slice U8
  /-- What IP was given, and what it left there. -/
  packet : Slice U8
  ipWire : Slice U8
  /-- What Link was given, and what it left there. -/
  framed : Slice U8
  linkWire : Slice U8

/-- The EtherType native Link writes for a next hop. -/
def ethernetKind : addresses.Address → U16
  | .V4 _ => IPV4
  | .V6 _ => IPV6

/-- The Stack's copy of the Link deadline after a frame to `hop`. -/
def linkDueAfter (hop : addresses.Address) (old : U64) (link : StackDriven.LinkState) : U64 :=
  match hop with
  | .V4 _ => old
  | .V6 _ => if link.due < link.arp_due then link.due else link.arp_due

/-- Native `emit_udp_eth` on `buf`: UDP wrote into the IP payload range, IP
wrapped that packet, Link wrote its header, and the frame was padded with zeros
to `plan.frame_len`. Nothing beyond the frame changed. -/
structure EthernetUdpWritten (mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr)
    (s s' : Stack R MB) (host host' : fictionet_layer_udp.Udp UM U P Rows Addr)
    (plan : tx.EthPlan) (buf out : Slice U8) (w : EthernetUdpSlices) : Prop where
  body : w.body.val = (buf.val.take plan.total.val).drop plan.hdr_len.val
  bodyLength : w.body.length = plan.total.val - plan.hdr_len.val
  udp : udpEmit mem host s.last_now w.body = ok (host', w.wire)
  wireLength : w.wire.length = w.body.length
  packet : w.packet.val = (buf.val.take plan.hdr_len.val).drop 14 ++ w.wire.val
  packetLength : w.packet.length = plan.total.val - 14
  ip : (ipLayer R MB).wrap s.ip s.last_now plan.ip_request w.packet = ok (s'.ip, w.ipWire)
  ipLength : w.ipWire.length = w.packet.length
  framed : w.framed.val = buf.val.take 14 ++ w.ipWire.val
  link : Link.wrap_resolved linkMem s.link s.last_now plan.link_request plan.mac w.framed =
    ok (s'.link, w.linkWire)
  linkLength : w.linkWire.length = plan.total.val
  out : out.val = w.linkWire.val ++ List.replicate (plan.frame_len.val - plan.total.val) 0#u8 ++
    buf.val.drop plan.frame_len.val
  stack : s' = { s with
    link := s'.link, ip := s'.ip, turn := .First
    link_due := linkDueAfter plan.link_request.next_hop s.link_due s'.link }

private theorem split_at {a : List U8} {i j k l : Nat} (h₁ : i ≤ j) (h₂ : j ≤ k) (h₃ : k ≤ l)
    (h₄ : l ≤ a.length) : ∃ p q r z t : List U8, a = p ++ q ++ r ++ z ++ t ∧ p.length = i ∧
      q.length = j - i ∧ r.length = k - j ∧ z.length = l - k := by
  refine ⟨a.take i, (a.take j).drop i, (a.take k).drop j, (a.take l).drop k, a.drop l, ?_, ?_, ?_, ?_, ?_⟩
  · have glue {m n : Nat} (le : m ≤ n) : a.take m ++ (a.take n).drop m = a.take n := by
      have : a.take m = (a.take n).take m := by rw [List.take_take, Nat.min_eq_left le]
      rw [this, List.take_append_drop]
    rw [glue h₁, glue h₂, glue h₃, List.take_append_drop]
  all_goals simp only [List.length_take, List.length_drop]; omega

/-- Opening the middle `m` of `p ++ m ++ t`, and writing `v` of its length back. -/
private theorem open_range {out : Slice U8} {p m t : List U8} {start stop : Usize}
    (parts : out.val = p ++ m ++ t) (head : p.length = start.val) (len : p.length + m.length = stop.val) :
    ∃ (sub : Slice U8) (back : Slice U8 → Slice U8),
      core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) out
        { start, «end» := stop } = ok (sub, back) ∧ sub.val = m ∧
      ∀ v : Slice U8, v.length = m.length → (back v).val = p ++ v.val ++ t := by
  have total : out.length = p.length + m.length + t.length := by
    rw [Slice.length, parts, List.length_append, List.length_append]
  obtain ⟨sub, back, run, read, write⟩ := Machines.Calls.index_range_mut out start stop ⟨by omega, by omega⟩
  refine ⟨sub, back, by rwa [Slice.index_mut_SliceIndexRangeUsizeSliceInst], ?_, fun v same => ?_⟩
  · rw [read, parts, List.slice, List.append_assoc, List.drop_left' head]
    exact List.take_left' (by omega)
  · change v.val.length = _ at same
    change out.val.length = _ at total
    rw [write, Machines.Calls.setSlice_eq (by omega), parts]
    congr 1
    · rw [List.append_assoc, List.take_left' head]
    · exact List.drop_left' (by rw [List.length_append]; omega)

/-- The same for a prefix. -/
private theorem open_prefix {out : Slice U8} {m t : List U8} {stop : Usize}
    (parts : out.val = m ++ t) (len : m.length = stop.val) :
    ∃ (sub : Slice U8) (back : Slice U8 → Slice U8),
      core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice U8) out
        { «end» := stop } = ok (sub, back) ∧ sub.val = m ∧
      ∀ v : Slice U8, v.length = m.length → (back v).val = v.val ++ t := by
  have total : out.length = m.length + t.length := by
    rw [Slice.length, parts, List.length_append]
  obtain ⟨sub, back, run, read, write⟩ := Machines.Calls.index_to_mut out stop (by omega)
  refine ⟨sub, back, by rwa [Slice.index_mut_SliceIndexRangeToUsizeSliceInst], ?_, fun v same => ?_⟩
  · rw [read, parts, List.slice, List.drop_zero]
    exact List.take_left' (by omega)
  · change v.val.length = _ at same
    change out.val.length = _ at total
    rw [write, Machines.Calls.setSlice_eq (by omega), parts, List.take_zero, List.nil_append]
    congr 1
    exact List.drop_left' (by omega)

theorem emit_udp_eth_written {mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr}
    {s s' : Stack R MB} {host host' : fictionet_layer_udp.Udp UM U P Rows Addr}
    {plan : tx.EthPlan} {buf out : Slice U8}
    (linkRoom : 14 ≤ plan.hdr_len.val) (ordered : plan.hdr_len.val ≤ plan.total.val)
    (fits : plan.total.val ≤ plan.frame_len.val) (room : plan.frame_len.val ≤ buf.length)
    (run : tx.Stack.emit_udp_eth mem s host plan buf = ok (s', host', out)) :
    ∃ w, EthernetUdpWritten mem s s' host host' plan buf out w := by
  obtain ⟨p, q, r, z, t, parts, lenP, lenQ, lenR, lenZ⟩ := split_at linkRoom ordered fits room
  have headerVal : HEADER.val = 14 := by simp [HEADER]
  have g₁ : HEADER ≤ plan.hdr_len := by change HEADER.val ≤ _; omega
  have g₂ : plan.hdr_len ≤ plan.total := ordered
  have g₃ : plan.total ≤ plan.frame_len := fits
  have g₄ : plan.frame_len ≤ buf.len := room
  unfold tx.Stack.emit_udp_eth at run
  simp only [g₁, g₂, g₃, g₄, decide_true, Bool.and_self, ↓reduceIte] at run
  obtain ⟨body, put₁, open₁, bodyVal, back₁⟩ := open_range (out := buf) (p := p ++ q) (m := r) (t := z ++ t)
    (start := plan.hdr_len) (stop := plan.total) (by rw [parts]; simp only [List.append_assoc])
    (by rw [List.length_append]; omega) (by rw [List.length_append]; omega)
  rw [open₁, bind_ok, uncurry_apply_pair] at run
  obtain ⟨⟨next, wire⟩, udpRun, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  have wireLen : wire.length = body.length := udp_emit_length udpRun
  have wireLenR : wire.val.length = r.length := by rw [← bodyVal]; exact wireLen
  obtain ⟨packet, put₂, open₂, packetVal, back₂⟩ := open_range (out := put₁ wire) (p := p) (m := q ++ wire.val)
    (t := z ++ t) (start := HEADER) (stop := plan.total)
    (by rw [back₁ wire wireLenR]; simp only [List.append_assoc]) (by omega)
    (by rw [List.length_append]; omega)
  rw [open₂, bind_ok, uncurry_apply_pair] at run
  obtain ⟨⟨ip, ipWire⟩, ipRun, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  have ipLen : ipWire.length = packet.length := ip_wrap_length ipRun
  have ipLenQ : ipWire.val.length = (q ++ wire.val).length := by rw [← packetVal]; exact ipLen
  have packetLen : packet.val.length = plan.total.val - 14 := by
    rw [packetVal, List.length_append]; omega
  obtain ⟨framed, put₃, open₃, framedVal, back₃⟩ := open_prefix (out := put₂ ipWire) (m := p ++ ipWire.val)
    (t := z ++ t) (stop := plan.total) (by rw [back₂ ipWire ipLenQ])
    (by rw [List.length_append] at ipLenQ ⊢; omega)
  rw [open₃, bind_ok, uncurry_apply_pair] at run
  obtain ⟨⟨link, linkWire⟩, linkRun, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  have linkLen : linkWire.length = framed.length := link_wrap_resolved_length linkRun
  have linkLenP : linkWire.val.length = (p ++ ipWire.val).length := by rw [← framedVal]; exact linkLen
  have linkTotal : linkWire.val.length = plan.total.val := by
    rw [List.length_append] at ipLenQ linkLenP; omega
  have wrote := back₃ linkWire linkLenP
  have padded : s' = { s with
        link, ip, turn := .First
        link_due := linkDueAfter plan.link_request.next_hop s.link_due link } ∧ host' = next ∧
      out.val = linkWire.val ++ List.replicate (plan.frame_len.val - plan.total.val) 0#u8 ++ t := by
    have finish : ∀ self : Stack R MB,
        ( (if plan.total < plan.frame_len then do
            let (tail, back) ← core.slice.index.Slice.index_mut
              (core.slice.index.SliceIndexRangeUsizeSlice U8) (put₃ linkWire)
              { start := plan.total, «end» := plan.frame_len }
            let zeros ← core.slice.Slice.fill core.clone.CloneU8 tail 0#u8
            ok ({ self with turn := layer.Turn.First }, next, back zeros)
          else ok ({ self with turn := layer.Turn.First }, next, put₃ linkWire) : Result _) = ok (s', host', out)) →
        s' = { self with turn := .First } ∧ host' = next ∧
          out.val = linkWire.val ++ List.replicate (plan.frame_len.val - plan.total.val) 0#u8 ++ t := by
      intro self rest
      by_cases short : plan.total < plan.frame_len
      · obtain ⟨tail, put₄, open₄, tailVal, back₄⟩ := open_range (out := put₃ linkWire) (p := linkWire.val)
          (m := z) (t := t) (start := plan.total) (stop := plan.frame_len)
          (by rw [wrote, List.append_assoc]) linkTotal (by omega)
        obtain ⟨zeros, filled, zerosVal⟩ := Machines.Calls.fill_zero tail
        simp only [short, ↓reduceIte, open₄, bind_ok, uncurry_apply_pair, filled, ok.injEq, Prod.mk.injEq] at rest
        have zerosLen : tail.length = plan.frame_len.val - plan.total.val := by
          rw [Slice.length, tailVal]; exact lenZ
        obtain ⟨rfl, rfl, rfl⟩ := rest
        refine ⟨rfl, rfl, ?_⟩
        rw [back₄ zeros (by rw [Slice.length, zerosVal, List.length_replicate, Slice.length, tailVal]),
          zerosVal, zerosLen]
      · simp only [short, ↓reduceIte, ok.injEq, Prod.mk.injEq] at rest
        obtain ⟨rfl, rfl, rfl⟩ := rest
        have none_ : plan.frame_len.val - plan.total.val = 0 := by
          have : ¬ plan.total.val < plan.frame_len.val := short
          omega
        have empty : z = [] := List.eq_nil_of_length_eq_zero (by omega)
        refine ⟨rfl, rfl, ?_⟩
        rw [wrote, none_, empty, List.replicate_zero, List.nil_append, List.append_nil]
    unfold linkDueAfter
    cases hop : plan.link_request.next_hop with
    | V4 a =>
      simp only [hop, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at run
      exact finish { s with link, ip } run
    | V6 a =>
      simp only [hop, bind_ok, uncurry_apply_pair, ↓reduceIte, StackEffect.sync_link_due_eq] at run
      by_cases due : link.due < link.arp_due
      · simp only [due, ↓reduceIte, bind_ok] at run ⊢
        exact finish { s with link, ip, link_due := link.due } run
      · simp only [due, ↓reduceIte, bind_ok] at run ⊢
        exact finish { s with link, ip, link_due := link.arp_due } run
  obtain ⟨rfl, rfl, outVal⟩ := padded
  have takeP : buf.val.take 14 = p := by
    rw [parts]; simp only [List.append_assoc]; exact List.take_left' lenP
  have takePQ : buf.val.take plan.hdr_len.val = p ++ q := by
    rw [parts, List.append_assoc, List.append_assoc]
    exact List.take_left' (by rw [List.length_append]; omega)
  have takePQR : buf.val.take plan.total.val = p ++ q ++ r := by
    rw [parts, List.append_assoc]
    exact List.take_left' (by simp only [List.length_append]; omega)
  refine ⟨⟨body, wire, packet, ipWire, framed, linkWire⟩, ?_, ?_, udpRun, wireLen, ?_, packetLen, ipRun, ipLen,
    ?_, linkRun, linkTotal, ?_, rfl⟩
  · rw [bodyVal, takePQR]
    exact (List.drop_left' (by rw [List.length_append]; omega)).symm
  · rw [Slice.length, bodyVal]; exact lenR
  · rw [packetVal, takePQ, List.drop_left' lenP]
  · rw [framedVal, takeP]
  · rw [outVal, parts]
    congr 1
    exact (List.drop_left' (by simp only [List.length_append]; omega)).symm

/-- On an Ethernet medium Link writes the header: the resolved destination, the
interface's own address and the EtherType of the next hop. The IP packet is
unchanged behind it. A frame to an IPv4 hop leaves the Link state alone. -/
theorem EthernetUdpWritten.octets {mem : fictionet_layer_udp.memory.Memory UM U P Rows Addr}
    {s s' : Stack R MB} {host host' : fictionet_layer_udp.Udp UM U P Rows Addr}
    {plan : tx.EthPlan} {buf out : Slice U8} {w : EthernetUdpSlices}
    (written : EthernetUdpWritten mem s s' host host' plan buf out w)
    (medium : s.link.medium = .Ethernet) (total : 14 ≤ plan.total.val) :
    w.linkWire.val = plan.mac.val ++ s'.link.address.val ++
      (core.num.U16.to_be_bytes (ethernetKind plan.link_request.next_hop)).val ++ w.ipWire.val ∧
    (∀ a, plan.link_request.next_hop = .V4 a → s'.link = s.link) := by
  have framedLen : 14 ≤ w.framed.length := by
    rw [← link_wrap_resolved_length written.link, written.linkLength]; exact total
  have behind : w.framed.val.drop 14 = w.ipWire.val := by
    have sizes := congrArg List.length written.framed
    have ipSize : w.ipWire.val.length = plan.total.val - 14 := written.ipLength.trans written.packetLength
    have all : w.framed.val.length = plan.total.val :=
      (link_wrap_resolved_length written.link).symm.trans written.linkLength
    rw [List.length_append] at sizes
    rw [written.framed]
    exact List.drop_left' (by omega)
  have header {src : Std.Array U8 6#usize} {k : U16} {out' : Slice U8}
      (wrote : write_header w.framed plan.mac src k = ok out') :
      out'.val = plan.mac.val ++ src.val ++ (core.num.U16.to_be_bytes k).val ++ w.ipWire.val := by
    obtain ⟨o, run, value⟩ := LinkStationSend.ok_of_spec
      (LinkStationSend.write_header_spec w.framed plan.mac src k framedLen)
    cases Library.ok_inj (run.symm.trans wrote)
    rw [value, behind]
  generalize linkAfter : s'.link = after
  generalize wireAfter : w.linkWire = wire
  have run := written.link
  rw [linkAfter, wireAfter] at run
  cases LinkEffect.wrap_resolved_to_run linkMem run with
  | bare ip => rw [medium] at ip; cases ip
  | v4 _ hop kind wrote =>
    rw [hop] at kind ⊢
    cases Library.ok_inj kind
    exact ⟨header wrote, fun _ _ => rfl⟩
  | v6 _ hop _ kind wrote =>
    rw [hop] at kind ⊢
    cases Library.ok_inj kind
    exact ⟨header wrote, fun _ h => by cases h⟩

#print axioms emit_udp_eth_written
#print axioms EthernetUdpWritten.octets

end StackGlue.Poll
