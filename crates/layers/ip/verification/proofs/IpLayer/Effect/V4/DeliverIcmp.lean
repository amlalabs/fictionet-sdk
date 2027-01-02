import IpLayer.Effect.V4.Reassembled

/-! What `v4.icmp` and `v4.deliver` run on an ICMPv4 message whose header is known: `deliver_icmp_eq`
and `deliver_redirect_eq`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
set_option autoImplicit false

namespace IpEffect

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

local notation "Answer" => fictionet_core.layer.Arrival
  (fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
    (fictionet_interface_datagrams.Errored (Slice U8)))
  fictionet_interface_packets.Taken

/-- The clock of `host` moved to `now` as an IPv4 arrival moves it: `Host.tick`, then `Host.set_now`
while it holds IPv4 static routes. -/
def ticked4 (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) :
    Result (Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) := do
  let (now1, host1) ← Host.tick mem host now
  if host1.routes4_len != 0#usize then Host.set_now mem host1 now1 else ok host1

/-- An Echo Request `message` answered: the clock moves, then `v4.echo` owes the reply. -/
def echoAnswered (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64)
    (h : fictionet_proto_ip.ipv4.Header) (message p : Slice U8)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :
    Result (Answer × Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) := do
  let (now1, host1) ← Host.tick mem host now
  let host2 ← if host1.routes4_len != 0#usize then Host.set_now mem host1 now1 else ok host1
  let i2 ← Slice.index_usize message 4#usize
  let i3 ← Slice.index_usize message 5#usize
  let i4 ← lift (core.num.U16.from_be_bytes (Array.make 2#usize [i2, i3]))
  let i5 ← Slice.index_usize message 6#usize
  let i6 ← Slice.index_usize message 7#usize
  let i7 ← lift (core.num.U16.from_be_bytes (Array.make 2#usize [i5, i6]))
  let host3 ← v4.echo mem host2 h { identifier := i4, sequence := i7 } p
  ok (fictionet_core.layer.Arrival.Done, host3)

/-- A Redirect `message` followed: the clock moves, then `v4.handle_redirect`. -/
def redirectFollowed (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64)
    (h : fictionet_proto_ip.ipv4.Header) (message : Slice U8)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :
    Result (Answer × Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) := do
  let (now1, host1) ← Host.tick mem host now
  let host2 ← if host1.routes4_len != 0#usize then Host.set_now mem host1 now1 else ok host1
  let host3 ← v4.handle_redirect mem host2 h.source message
  ok (fictionet_core.layer.Arrival.Done, host3)

/-- The datagram `p` with the header `h` carries the ICMP message `message`, whose checksum adds up
to `sum` (0 when it is good). -/
structure IcmpDatagram (h : fictionet_proto_ip.ipv4.Header) (p message : Slice U8) (sum : U16) :
    Prop where
  taken : v4.taken_ingress p = ok (some h)
  icmp : h.protocol = 1#u8
  sliced : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) p
    { start := h.header_len, «end» := h.total_len } = ok message
  checksum : fictionet_codec.checksum.internet message = ok sum

private theorem bind_same {α β : Type} (x : Result α) {f g : α → Result β} (same : ∀ a, f a = g a) :
    (x >>= f) = (x >>= g) := by rw [funext same]

private theorem ticked_then {β : Type} (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64)
    (f : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 → Result β) :
    (ticked4 mem host now >>= f) =
      (Host.tick mem host now >>= fun r =>
        (if r.2.routes4_len != 0#usize then Host.set_now mem r.2 r.1 else ok r.2) >>= f) :=
  bind_assoc_eq _ _ _

private theorem ticked_done (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) :
    (ticked4 mem host now >>= fun host1 =>
      (ok (fictionet_core.layer.Arrival.Done, host1) :
        Result (Answer × Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6))) =
      (Host.tick mem host now >>= fun r =>
        if r.2.routes4_len != 0#usize then
          Host.set_now mem r.2 r.1 >>= fun host2 => ok (fictionet_core.layer.Arrival.Done, host2)
        else ok (fictionet_core.layer.Arrival.Done, r.2)) := by
  rw [ticked_then]
  refine bind_same _ fun r => ?_
  by_cases routed : (r.2.routes4_len != 0#usize) = true
  · simp only [routed, ↓reduceIte]
  · simp only [routed, Bool.false_eq_true, ↓reduceIte, bind_tc_ok]

/-- What `v4.deliver` runs on an ICMP message. A short or damaged one is dropped. An Echo Request to
an own address needs room among the owed messages: with none left once those that no longer fit are
dropped it is not taken. One with a reply longer than the longest one owed only moves the clock. A Redirect is followed whatever is owed. -/
theorem deliver_icmp_eq
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64)
    {h : fictionet_proto_ip.ipv4.Header} (arrived : v4.Arrived) {p message : Slice U8} {sum : U16}
    (is : IcmpDatagram h p message sum) :
    v4.deliver mem host now h arrived p =
      (if (Slice.len message < 8#usize) || (sum != 0#u16) then do
        let host1 ← ticked4 mem host now
        ok (fictionet_core.layer.Arrival.Done, host1)
      else do
        let kind ← Slice.index_usize message 0#usize
        if kind = 8#u8 then do
          let ours ← castOurs arrived.cast
          if ours then do
            let reply ← v4.HEADER + Slice.len message
            let most ← icmp.Icmp.longest mem host.icmp
            if reply <= most then do
              let len ← v4.HEADER + Slice.len message
              let (room, host1) ← Host.room_for_answer mem host now len
              if room then echoAnswered mem now h message p host1
              else ok (fictionet_core.layer.Arrival.Done, host1)
            else do
              let host1 ← ticked4 mem host now
              ok (fictionet_core.layer.Arrival.Done, host1)
          else do
            let host1 ← ticked4 mem host now
            ok (fictionet_core.layer.Arrival.Done, host1)
        else if kind = 5#u8 then redirectFollowed mem now h message host
        else do
          let host1 ← ticked4 mem host now
          if ((kind != 3#u8) && (kind != 11#u8)) && (kind != 12#u8) then
            ok (fictionet_core.layer.Arrival.Done, host1)
          else do
            let quoted ← v4.quoted mem host1 h arrived p
            match quoted with
            | none => ok (fictionet_core.layer.Arrival.Done, host1)
            | some e => ok (fictionet_core.layer.Arrival.Up e, host1)) := by
  have protocol : h.protocol = v4.ICMP := by rw [is.icmp]; unfold v4.ICMP; rfl
  unfold v4.deliver v4.icmp
  simp only [protocol, ↓reduceIte, is.taken, bind_ok, is.sliced, is.checksum]
  by_cases bad : ((Slice.len message < 8#usize) || (sum != 0#u16)) = true
  · simp only [bad, ↓reduceIte]; exact (ticked_done mem host now).symm
  · simp only [bad, Bool.false_eq_true, ↓reduceIte]
    refine bind_same _ fun kind => ?_
    by_cases echo : kind = 8#u8
    · simp only [echo, ↓reduceIte]
      refine bind_same _ fun ours => ?_
      cases ours with
      | true =>
        simp only [↓reduceIte]
        refine bind_same _ fun len => bind_same _ fun most => ?_
        split
        · rfl
        · exact (ticked_done mem host now).symm
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact (ticked_done mem host now).symm
    · simp only [echo, ↓reduceIte]
      by_cases redirect : kind = 5#u8
      · simp only [redirect, ↓reduceIte]; rfl
      · simp only [redirect, ↓reduceIte]
        exact (ticked_then mem host now _).symm

/-- A good Redirect of at least 8 octets is followed, whatever the host owes. -/
theorem deliver_redirect_eq
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64)
    {h : fictionet_proto_ip.ipv4.Header} (arrived : v4.Arrived) {p message : Slice U8}
    (is : IcmpDatagram h p message 0#u16) (long : 8 ≤ message.length)
    (kind : Slice.index_usize message 0#usize = ok 5#u8) :
    v4.deliver mem host now h arrived p = (do
      let host1 ← ticked4 mem host now
      let host2 ← v4.handle_redirect mem host1 h.source message
      ok (fictionet_core.layer.Arrival.Done, host2)) := by
  have notShort : ¬ (Slice.len message < 8#usize) := by
    change ¬ message.length < 8
    omega
  rw [deliver_icmp_eq mem host now arrived is]
  simp only [notShort, decide_false, bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    kind]
  refine (bind_ok _ _).trans ?_
  simp only [show ¬ (5#u8 = 8#u8) by decide, ↓reduceIte]
  exact (ticked_then mem host now _).symm

end IpEffect
