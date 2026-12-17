import StackProofs.Top.Glue.PollUdpColdWildcardPublicEgressTcpLowerLength
import StackProofs.Top.Glue.PollUdpColdWildcardPublicEgressEthernetFrame
import LinkLayer.Lemmas.StationSend

/-! # The octets native `emit_tcp_eth` writes

A read-back of one native run on a buffer with room for the frame. To an IPv4
next hop the Stack writes the Ethernet header itself. On an Ethernet medium
that is what Link's `wrap_resolved` writes, so one account covers both next
hops. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_link
open StackDriven.Prepare (ipLayer)
open StackEffect.Tx (ipMem linkMem)
open StackGlue (tcpLayer)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {T B G C O : Type}

/-- Native `emit_tcp_eth` on `buf`: TCP wrote into the IP payload range, IP
wrapped that packet, Link's header was written, and the frame was padded with
zeros to `plan.frame_len`. Nothing beyond the frame changed. -/
structure EthernetTcpWritten (mem : fictionet_layer_tcp.memory.Memory T B G C O)
    (s s' : Stack R MB) (host host' : fictionet_layer_tcp.Tcp T B G C O)
    (plan : tx.EthPlan) (buf out : Slice U8) (w : EthernetUdpSlices) : Prop where
  body : w.body.val = (buf.val.take plan.total.val).drop plan.hdr_len.val
  bodyLength : w.body.length = plan.total.val - plan.hdr_len.val
  tcp : (tcpLayer mem).emit host s.last_now w.body = ok (host', w.wire)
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
    link := s'.link, ip := s'.ip, turn := .Second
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

theorem emit_tcp_eth_written {mem : fictionet_layer_tcp.memory.Memory T B G C O}
    {s s' : Stack R MB} {host host' : fictionet_layer_tcp.Tcp T B G C O}
    {plan : tx.EthPlan} {buf out : Slice U8} (medium : s.link.medium = .Ethernet)
    (linkRoom : 14 ≤ plan.hdr_len.val) (ordered : plan.hdr_len.val ≤ plan.total.val)
    (fits : plan.total.val ≤ plan.frame_len.val) (room : plan.frame_len.val ≤ buf.length)
    (run : tx.Stack.emit_tcp_eth mem s host plan buf = ok (s', host', out)) :
    ∃ w, EthernetTcpWritten mem s s' host host' plan buf out w := by
  obtain ⟨p, q, r, z, t, parts, lenP, lenQ, lenR, lenZ⟩ := split_at linkRoom ordered fits room
  have headerVal : HEADER.val = 14 := by simp [HEADER]
  have g₁ : HEADER ≤ plan.hdr_len := by change HEADER.val ≤ _; omega
  have g₂ : plan.hdr_len ≤ plan.total := ordered
  have g₃ : plan.total ≤ plan.frame_len := fits
  have g₄ : plan.frame_len ≤ buf.len := room
  unfold tx.Stack.emit_tcp_eth at run
  simp only [g₁, g₂, g₃, g₄, decide_true, Bool.and_self, ↓reduceIte] at run
  obtain ⟨used, put₀, open₀, usedVal, back₀⟩ := open_prefix (out := buf) (m := p ++ q ++ r ++ z) (t := t)
    (stop := plan.frame_len) parts (by simp only [List.length_append]; omega)
  rw [open₀, bind_ok, uncurry_apply_pair] at run
  obtain ⟨body, put₁, open₁, bodyVal, back₁⟩ := open_range (out := used) (p := p ++ q) (m := r) (t := z)
    (start := plan.hdr_len) (stop := plan.total) usedVal
    (by rw [List.length_append]; omega) (by rw [List.length_append]; omega)
  rw [open₁, bind_ok, uncurry_apply_pair] at run
  obtain ⟨⟨next, wire⟩, tcpRun, afterTcp⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at afterTcp
  have wireLen : wire.length = body.length := tcp_emit_length tcpRun
  have wireLenR : wire.val.length = r.length := by rw [← bodyVal]; exact wireLen
  obtain ⟨packet, put₂, open₂, packetVal, back₂⟩ := open_range (out := put₁ wire) (p := p) (m := q ++ wire.val)
    (t := z) (start := HEADER) (stop := plan.total)
    (by rw [back₁ wire wireLenR]; simp only [List.append_assoc]) (by omega)
    (by rw [List.length_append]; omega)
  rw [open₂, bind_ok, uncurry_apply_pair] at afterTcp
  obtain ⟨⟨ip, ipWire⟩, ipRun, afterIp⟩ := Library.bind_ok_inv afterTcp
  simp only [uncurry_apply_pair] at afterIp
  have ipLen : ipWire.length = packet.length := ip_wrap_length ipRun
  have ipLenQ : ipWire.val.length = (q ++ wire.val).length := by rw [← packetVal]; exact ipLen
  have packetLen : packet.val.length = plan.total.val - 14 := by
    rw [packetVal, List.length_append]; omega
  have wrapped := back₂ ipWire ipLenQ
  obtain ⟨framed, put₃, open₃, framedVal, back₃⟩ := open_prefix (out := put₂ ipWire) (m := p ++ ipWire.val)
    (t := z) (stop := plan.total) wrapped
    (by rw [List.length_append] at ipLenQ ⊢; omega)
  have framedLen : framed.val.length = plan.total.val := by
    rw [framedVal]; rw [List.length_append] at ipLenQ ⊢; omega
  have finish : ∀ (self : Stack R MB) (linkWire out₃ : Slice U8), linkWire.val.length = plan.total.val →
      out₃.val = linkWire.val ++ z →
      (if plan.total < out₃.len then do
          let (tail, back) ← core.slice.index.Slice.index_mut
            (core.slice.index.SliceIndexRangeFromUsizeSlice U8) out₃ { start := plan.total }
          let zeros ← core.slice.Slice.fill core.clone.CloneU8 tail 0#u8
          ok ({ self with turn := layer.Turn.Second }, next, put₀ (back zeros))
        else ok ({ self with turn := layer.Turn.Second }, next, put₀ out₃) : Result _) = ok (s', host', out) →
      s' = { self with turn := .Second } ∧ host' = next ∧
        out.val = linkWire.val ++ List.replicate (plan.frame_len.val - plan.total.val) 0#u8 ++ t := by
    intro self linkWire out₃ linkLen wrote rest
    have outLen : out₃.len.val = plan.frame_len.val := by
      rw [Slice.len_val]; change out₃.val.length = _
      rw [wrote, List.length_append]; omega
    by_cases short : plan.total < out₃.len
    · obtain ⟨put₄, open₄, back₄⟩ := Machines.Calls.index_from out₃ plan.total (by
        rw [← Slice.len_val]; exact Nat.le_of_lt short)
      obtain ⟨zeros, filled, zerosVal⟩ := Machines.Calls.fill_zero (out₃.drop plan.total)
      have tailLen : (out₃.drop plan.total).length = plan.frame_len.val - plan.total.val := by
        rw [← outLen, Slice.len_val]; simp [Slice.length]
      rw [tailLen] at zerosVal
      simp only [short, ↓reduceIte, Slice.index_mut_SliceIndexRangeFromUsizeSliceInst, open₄, bind_ok,
        uncurry_apply_pair, filled, ok.injEq, Prod.mk.injEq] at rest
      obtain ⟨rfl, rfl, rfl⟩ := rest
      have padded : (put₄ zeros).val = linkWire.val ++ List.replicate (plan.frame_len.val - plan.total.val) 0#u8 := by
        have fit : plan.total.val + zeros.val.length ≤ out₃.val.length := by
          rw [zerosVal, List.length_replicate, wrote, List.length_append]; omega
        rw [back₄, Machines.Calls.setSlice_eq fit, zerosVal, wrote, List.take_left' linkLen,
          List.drop_eq_nil_of_le (by rw [List.length_append, List.length_replicate]; omega), List.append_nil]
      refine ⟨rfl, rfl, ?_⟩
      rw [back₀ _ (by
        change (put₄ zeros).val.length = _
        rw [padded]; simp only [List.length_append, List.length_replicate]; omega), padded]
    · simp only [short, ↓reduceIte, ok.injEq, Prod.mk.injEq] at rest
      obtain ⟨rfl, rfl, rfl⟩ := rest
      have none_ : plan.frame_len.val - plan.total.val = 0 := by
        have : ¬ plan.total.val < out₃.len.val := short
        omega
      have empty : z = [] := List.eq_nil_of_length_eq_zero (by omega)
      refine ⟨rfl, rfl, ?_⟩
      rw [back₀ _ (by
        change out₃.val.length = _
        rw [wrote]; simp only [List.length_append]; omega), wrote, none_, empty, List.replicate_zero]
  obtain ⟨link, linkWire, linkRun, linkTotal, stack, host, outVal⟩ : ∃ link linkWire,
      Link.wrap_resolved linkMem s.link s.last_now plan.link_request plan.mac framed = ok (link, linkWire) ∧
      linkWire.val.length = plan.total.val ∧
      s' = { s with
        link, ip, turn := .Second
        link_due := linkDueAfter plan.link_request.next_hop s.link_due link } ∧ host' = next ∧
      out.val = linkWire.val ++ List.replicate (plan.frame_len.val - plan.total.val) 0#u8 ++ t := by
    unfold linkDueAfter
    cases hop : plan.link_request.next_hop with
    | V4 a =>
      obtain ⟨frame, write, frameVal⟩ := LinkStationSend.ok_of_spec
        (LinkStationSend.write_header_spec framed plan.mac s.link.address IPV4 (by
          change 14 ≤ framed.val.length; omega))
      obtain ⟨whole, writeWhole, wholeVal⟩ := LinkStationSend.ok_of_spec
        (LinkStationSend.write_header_spec (put₂ ipWire) plan.mac s.link.address IPV4 (by
          change 14 ≤ (put₂ ipWire).val.length
          rw [wrapped, ← framedVal, List.length_append]; omega))
      have frameLen : frame.val.length = plan.total.val := by
        have addr : s.link.address.val.length = 6 := by simp
        have mac : plan.mac.val.length = 6 := by simp
        have kind : (core.num.U16.to_be_bytes IPV4).val.length = 2 := by simp
        rw [frameVal]
        simp only [List.length_append, List.length_drop, addr, mac, kind]; omega
      have both : whole.val = frame.val ++ z := by
        rw [wholeVal, frameVal, wrapped, ← framedVal, List.drop_append_of_le_length (by omega)]
        simp only [List.append_assoc]
      have bytes : core.num.U16.to_be_bytes IPV4 = Std.Array.make 2#usize [8#u8, 0#u8] := by
        apply Std.Array.ext
        simp [core.num.U16.to_be_bytes, Std.Array.from_val, Std.Array.make,
          BitVec.toBEBytes, LinkStationSend.le16, IPV4]
        decide
      unfold write_header at writeWhole
      simp only [bytes, lift, bind_ok] at writeWhole
      obtain ⟨⟨_, _⟩, dstField, rest⟩ := Library.bind_ok_inv writeWhole
      obtain ⟨_, dstWrite, rest⟩ := Library.bind_ok_inv rest
      obtain ⟨⟨_, _⟩, srcField, rest⟩ := Library.bind_ok_inv rest
      obtain ⟨_, srcWrite, rest⟩ := Library.bind_ok_inv rest
      obtain ⟨⟨_, _⟩, typeField, rest⟩ := Library.bind_ok_inv rest
      obtain ⟨_, typeWrite, rest⟩ := Library.bind_ok_inv rest
      have written := Library.ok_inj rest
      simp only [hop, dstField, dstWrite, srcField, srcWrite, typeField, typeWrite, written, lift,
        bind_ok, uncurry_apply_pair] at afterIp
      refine ⟨s.link, frame, LinkEffect.wrap_resolved_of_run linkMem (.v4 medium hop (by rw [hop]; rfl) write),
        frameLen, ?_⟩
      exact finish { s with ip } frame whole frameLen both afterIp
    | V6 a =>
      simp only [hop, open₃, bind_ok, uncurry_apply_pair] at afterIp
      obtain ⟨⟨self, out₃⟩, middle, rest⟩ := Library.bind_ok_inv afterIp
      obtain ⟨⟨link, linkWire⟩, linkRun, middle⟩ := Library.bind_ok_inv middle
      simp only [uncurry_apply_pair, StackEffect.sync_link_due_eq] at middle
      have linkLen : linkWire.val.length = plan.total.val := (link_wrap_resolved_length linkRun).trans framedLen
      have wrote := back₃ linkWire (by
        change linkWire.val.length = _
        rw [linkLen, ← framedVal, framedLen])
      refine ⟨link, linkWire, linkRun, linkLen, ?_⟩
      by_cases due : link.due < link.arp_due
      · simp only [due, ↓reduceIte, bind_ok, ok.injEq, Prod.mk.injEq] at middle ⊢
        obtain ⟨rfl, rfl⟩ := middle
        exact finish { s with link, ip, link_due := link.due } linkWire _ linkLen wrote rest
      · simp only [due, ↓reduceIte, bind_ok, ok.injEq, Prod.mk.injEq] at middle ⊢
        obtain ⟨rfl, rfl⟩ := middle
        exact finish { s with link, ip, link_due := link.arp_due } linkWire _ linkLen wrote rest
  subst stack host
  have takeP : buf.val.take 14 = p := by
    rw [parts]; simp only [List.append_assoc]; exact List.take_left' lenP
  have takePQ : buf.val.take plan.hdr_len.val = p ++ q := by
    rw [parts, List.append_assoc, List.append_assoc]
    exact List.take_left' (by rw [List.length_append]; omega)
  have takePQR : buf.val.take plan.total.val = p ++ q ++ r := by
    rw [parts, List.append_assoc]
    exact List.take_left' (by simp only [List.length_append]; omega)
  refine ⟨⟨body, wire, packet, ipWire, framed, linkWire⟩, ?_, ?_, tcpRun, wireLen, ?_, packetLen, ipRun, ipLen,
    ?_, linkRun, linkTotal, ?_, rfl⟩
  · rw [bodyVal, takePQR]
    exact (List.drop_left' (by rw [List.length_append]; omega)).symm
  · rw [Slice.length, bodyVal]; exact lenR
  · rw [packetVal, takePQ, List.drop_left' lenP]
  · rw [framedVal, takeP]
  · rw [outVal, parts]
    congr 1
    exact (List.drop_left' (by simp only [List.length_append]; omega)).symm

/-- What Link was given is the range it fills, then IP's packet. -/
theorem EthernetTcpWritten.behind {mem : fictionet_layer_tcp.memory.Memory T B G C O}
    {s s' : Stack R MB} {host host' : fictionet_layer_tcp.Tcp T B G C O}
    {plan : tx.EthPlan} {buf out : Slice U8} {w : EthernetUdpSlices}
    (written : EthernetTcpWritten mem s s' host host' plan buf out w) (total : 14 ≤ plan.total.val) :
    w.framed.length = plan.total.val ∧ w.framed.val.drop 14 = w.ipWire.val := by
  have all : w.framed.length = plan.total.val :=
    (link_wrap_resolved_length written.link).symm.trans written.linkLength
  refine ⟨all, ?_⟩
  have sizes := congrArg List.length written.framed
  have inner : w.ipWire.val.length = plan.total.val - 14 := written.ipLength.trans written.packetLength
  have whole : w.framed.val.length = plan.total.val := all
  rw [List.length_append] at sizes
  rw [written.framed]
  exact List.drop_left' (by omega)

/-- On an Ethernet medium the frame starts with the resolved destination, the
interface's own address and the EtherType of the next hop. IP's packet is
unchanged behind it. -/
theorem EthernetTcpWritten.octets {mem : fictionet_layer_tcp.memory.Memory T B G C O}
    {s s' : Stack R MB} {host host' : fictionet_layer_tcp.Tcp T B G C O}
    {plan : tx.EthPlan} {buf out : Slice U8} {w : EthernetUdpSlices}
    (written : EthernetTcpWritten mem s s' host host' plan buf out w)
    (medium : s.link.medium = .Ethernet) (total : 14 ≤ plan.total.val) :
    w.linkWire.val = plan.mac.val ++ s'.link.address.val ++
      (core.num.U16.to_be_bytes (ethernetKind plan.link_request.next_hop)).val ++ w.ipWire.val := by
  obtain ⟨framedLen, behind⟩ := written.behind total
  have header {src : Std.Array U8 6#usize} {k : U16} {out' : Slice U8}
      (wrote : write_header w.framed plan.mac src k = ok out') :
      out'.val = plan.mac.val ++ src.val ++ (core.num.U16.to_be_bytes k).val ++ w.ipWire.val := by
    obtain ⟨o, run, value⟩ := LinkStationSend.ok_of_spec
      (LinkStationSend.write_header_spec w.framed plan.mac src k (by omega))
    cases Library.ok_inj (run.symm.trans wrote)
    rw [value, behind]
  generalize linkAfter : s'.link = after
  generalize wireAfter : w.linkWire = wire
  have run := written.link
  rw [linkAfter, wireAfter] at run
  cases LinkEffect.wrap_resolved_to_run linkMem run with
  | bare ip => rw [medium] at ip; cases ip
  | v4 _ hop kind wrote | v6 _ hop _ kind wrote =>
    rw [hop] at kind ⊢
    cases Library.ok_inj kind
    exact header wrote

#print axioms emit_tcp_eth_written
#print axioms EthernetTcpWritten.behind
#print axioms EthernetTcpWritten.octets

end StackGlue.Poll
