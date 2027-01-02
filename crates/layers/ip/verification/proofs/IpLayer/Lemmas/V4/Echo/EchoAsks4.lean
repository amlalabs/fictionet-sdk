import IpLayer.Lemmas.MessageLost
import IpLayer.Lemmas.V4.Deliver.QuietIcmp4
import IpLayer.Lemmas.V4.Echo.EchoRequest
import IpLayer.Top.Routed.OwedSettled

/-! # An IPv4 Echo Request asks for the room of its reply

`RoutedInv.asks_echo4`: it gets that room, the memory refuses the octets, or no place is free. `v4.deliver` is run here, and the ring
is named: these facts are about the inside of an arrival. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4} {r6 : List routes.Route6}
  {g4 : List U32} {g6 : List U128} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}
  {p : Slice U8} {h : fictionet_proto_ip.ipv4.Header} {now : U64}

/-- `v4.deliver` of an Echo Request to the host asks for room for the reply, `len` octets; then it moves the clock and answers.
When the reply is longer than the longest one that the host owes, it only moves the clock. -/
theorem echo_run (taken : v4.taken_ingress p = ok (some h)) (icmp : h.protocol = 1#u8)
    (checks : ChecksumVerifies (payload4 (wire p.val))) (long : 8 ≤ (payload4 (wire p.val)).length)
    (kind : byteAt (payload4 (wire p.val)) 0 = 8) (link : fictionet_interface_packets.LinkCast)
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) {len : Usize}
    (octets : len.val = 20 + (payload4 (wire p.val)).length) :
    ∃ request : fictionet_proto_ip.icmp.Echo,
      (∃ code, icmp4Meaning (payload4 (wire p.val)) = some (.echo code request.identifier.bv request.sequence.bv
        ((payload4 (wire p.val)).drop 8))) ∧
      ∀ host, v4.deliver mem host now h { cast := .Ours, link } p =
        let answered := fun host => do
          let host1 ← IpEffect.ticked4 mem host now
          let host2 ← v4.echo mem host1 h request p
          ok (fictionet_core.layer.Arrival.Done, host2)
        (do
          let most ← fictionet_layer_ip.icmp.Icmp.longest mem host.icmp
          if len <= most then do
            let (room, host1) ← Host.room_for_answer mem host now len
            if room then answered host1 else ok (.Done, host1)
          else do
            let host1 ← IpEffect.ticked4 mem host now
            ok (.Done, host1)) := by
  obtain ⟨message, sum, is, means, good⟩ := icmp_datagram taken icmp
  rw [← means] at long kind octets ⊢
  obtain ⟨type, readType, typeIs⟩ := message_type long
  obtain rfl : type = 8#u8 := UScalar.eq_of_val_eq (typeIs.symm.trans kind)
  obtain ⟨i2, i3, i5, i6, read2, read3, read5, read6, asks⟩ := echo_request long kind
  refine ⟨{ identifier := _, sequence := _ }, ⟨_, asks⟩, fun host => ?_⟩
  have answers (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :
      IpEffect.echoAnswered mem now h message p host = (do
        let host1 ← IpEffect.ticked4 mem host now
        let host2 ← v4.echo mem host1 h
          { identifier := core.num.U16.from_be_bytes (Array.make 2#usize [i2, i3])
            sequence := core.num.U16.from_be_bytes (Array.make 2#usize [i5, i6]) } p
        ok (fictionet_core.layer.Arrival.Done, host2)) := by
    obtain ⟨_, _, tick⟩ := host_tick_val mem host now
    unfold IpEffect.echoAnswered IpEffect.ticked4
    rw [tick.run, bind_ok, bind_ok]
    simp only [read2, read3, read5, read6, lift, bind_ok]
    rfl
  rw [IpEffect.deliver_icmp_eq mem host now { cast := .Ours, link } is, ite_eq_right (by
      rw [wire_length] at long
      simp [good.mpr checks, show ¬ (Slice.len message < 8#usize) by change ¬ message.val.length < 8; omega]),
    readType, bind_ok]
  have reply := echo_reply_length (message := message) (by rwa [wire_length] at octets)
  simp only [↓reduceIte, show IpEffect.castOurs .Ours = ok true from rfl, reply, bind_ok, answers]
  rfl

/-- An Echo Request without room for the reply (`len` octets) gets none, and the call ends. -/
private theorem deliver_echo4_no_room {host host1 : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (taken : v4.taken_ingress p = ok (some h)) (icmp : h.protocol = 1#u8)
    (checks : ChecksumVerifies (payload4 (wire p.val))) (long : 8 ≤ (payload4 (wire p.val)).length)
    (kind : byteAt (payload4 (wire p.val)) 0 = 8) (link : fictionet_interface_packets.LinkCast) {len : Usize}
    (octets : len.val = 20 + (payload4 (wire p.val)).length) {most : Usize} (longest : fictionet_layer_ip.icmp.Icmp.longest mem host.icmp = ok most)
    (short : len ≤ most) (none_ : Host.room_for_answer mem host now len = ok (false, host1)) :
    v4.deliver mem host now h { cast := .Ours, link } p = ok (.Done, host1) := by
  obtain ⟨_, _, run⟩ := echo_run taken icmp checks long kind link mem now octets
  rw [run, longest, bind_ok, ite_eq_left short, none_, bind_ok]; rfl

/-- Why `v4.deliver` goes on with an Echo Request to the host `asked`, whose reply has `len` octets: it found room for the reply,
which left the host of `s`, or the reply is longer than the longest one that the host owes. -/
inductive EchoTaken (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (asked : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (now : U64) (len : Usize) : Prop
  | room {most : Usize} (longest : icmp.Icmp.longest mem asked.icmp = ok most) (is : most.val = min s.reasm.data_max.val 65535 + 40)
      (short : len.val ≤ min s.reasm.data_max.val 65535 + 40)
      (asks : Host.room_for_answer mem asked now len = ok (true, s.host)) (place : q.messages < q.ring)
      (room : HasRoom mem s.host.icmp q.owed len.val)
  | long (same : asked = s.host) (long : min s.reasm.data_max.val 65535 + 40 < len.val)

/-- What `v4.deliver` makes of the Echo Request `p` to the host of `s` once its first messages that fit no more are gone, which left
`host` and `q`: it goes on with the reply, or the memory refused the octets and the call ends. -/
inductive EchoAsked4 (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (c : Config) (e4 : List Cidr4) (e6 : Addresses6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128) (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (now : U64) (h : fictionet_proto_ip.ipv4.Header) (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) : Prop
  | taken {len : Usize} {ring} (octets : len.val = 20 + (payload4 (wire p.val)).length)
      (taken : EchoTaken mem s.host { s with host := { host with icmp := ring } } q now len)
      (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 { s with host := { host with icmp := ring } } q)
  | refused {no ring} (run : v4.deliver mem s.host now h { cast := .Ours, link } p = ok (.Done, { host with icmp := ring }))
      (asks : q.Asks ((wire p.val).length + 48) ∧ q.MayAsk (q.kept + ((wire p.val).length + 48)) no)
      (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 { s with host := { host with icmp := ring } } { q with refused := q.refused ++ [no] })

/-- **An Echo Request asks for the room of its reply.** With a full ring the messages at its head that fit no more go first, and when
none of its places is free then, the call ends. Else the request goes on from any state of the rules that the host is in. -/
theorem RoutedInv.asks_echo4 (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) (now : U64)
    (taken : v4.taken_ingress p = ok (some h)) (icmp : h.protocol = 1#u8) (checks : ChecksumVerifies (payload4 (wire p.val)))
    (long : 8 ≤ (payload4 (wire p.val)).length) (kind : byteAt (payload4 (wire p.val)) 0 = 8)
    (link : fictionet_interface_packets.LinkCast) :
    EchoAsked4 mem c e4 e6 r4 r6 g4 g6 s now h link p s.host q ∨
      s.host.icmp.most.val ≤ s.host.icmp.len.val ∧ ∃ host drops left, OwedSettled mem c e4 e6 r4 r6 g4 g6 s q now host drops left ∧
        (host.icmp.most.val ≤ host.icmp.len.val ∧ v4.deliver mem s.host now h { cast := .Ours, link } p = ok (.Done, host) ∨
          ∀ q, RoutedInv mem c e4 e6 r4 r6 g4 g6 { s with host } q → EchoAsked4 mem c e4 e6 r4 r6 g4 g6 s now h link p host q) := by
  obtain ⟨len, octets⟩ := echo_octets p
  obtain ⟨most, longest, is⟩ := inv.longest_spec
  by_cases short : len ≤ most
  swap
  · exact .inl (.taken octets (.long rfl (by scalar_tac)) inv)
  have info := taken_ingress_spec p
  rw [taken, WP.spec_ok] at info
  have within : len.val ≤ (wire p.val).length + 48 := by
    have := payload4_length info.1.well_formed
    have := info.1.well_formed.fields.total_le_len
    omega
  have asks {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State} (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 { s with host } q)
      (places : Host.place_for_answer mem s.host now = ok (true, host)) (free : host.icmp.len.val < host.icmp.most.val) :
      EchoAsked4 mem c e4 e6 r4 r6 g4 g6 s now h link p host q := by
    have free := inv.room_iff.mpr free
    have short' : len.val ≤ min s.reasm.data_max.val 65535 + 40 := by scalar_tac
    obtain ⟨full, -⟩ | ⟨-, room, ring, no, run, asked⟩ :=
      RoutedInv.answer_room places inv (short'.trans (by omega)) (decide_eq_true free).symm
    · exact absurd free (Nat.not_lt.mpr full)
    have after := inv.asked asked
    cases asked with
    | room _ room => exact .taken octets (.room longest is short' run free room) (by simpa using after)
    | refused _ _ lost =>
      exact .refused (deliver_echo4_no_room taken icmp checks long kind link octets longest short run)
        ⟨lost.late.mono within, lost.may.mono (Nat.add_le_add_left within _)⟩ after
  by_cases full : s.host.icmp.most.val ≤ s.host.icmp.len.val
  swap
  · exact .inl (asks inv (IpEffect.place_for_answer_free (Nat.not_le.mp full)) (Nat.not_le.mp full))
  obtain ⟨host, drops, left, settled⟩ := inv.settles now
  have places := IpEffect.place_for_answer_full full settled.run
  refine .inr ⟨full, host, drops, left, settled, ?_⟩
  by_cases still : host.icmp.most.val ≤ host.icmp.len.val
  · rw [decide_eq_false (p := host.icmp.len < host.icmp.most) (Nat.not_lt.mpr still)] at places
    exact .inl ⟨still, deliver_echo4_no_room taken icmp checks long kind link octets longest short
      (IpEffect.room_for_answer_unplaced places len)⟩
  · rw [decide_eq_true (p := host.icmp.len < host.icmp.most) (Nat.not_le.mp still)] at places
    exact .inr fun _ inv => asks inv places (Nat.not_le.mp still)

end IpLayerTop
