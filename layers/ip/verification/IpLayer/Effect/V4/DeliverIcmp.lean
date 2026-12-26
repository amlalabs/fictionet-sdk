import IpLayer.Effect.V4.Reassembled

/-! What `v4.icmp` and `v4.deliver` run on an ICMPv4 message: `deliver_icmp_eq` and
`deliver_redirect_eq` for a datagram whose header is known, `icmp_ran` for any octets. -/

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
dropped it is not taken. A Redirect is followed whatever is owed. -/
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
          if ours then
            if host.icmp.len >= host.icmp.count then do
              let host1 ← Host.settle_owed mem host now
              if host1.icmp.len >= host1.icmp.count then ok (fictionet_core.layer.Arrival.Done, host1)
              else echoAnswered mem now h message p host1
            else echoAnswered mem now h message p host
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
      | true => simp only [↓reduceIte]; rfl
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

theorem ticked4_of {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {host moved after : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now clock : U64}
    (ticked : Host.tick mem host now = ok (clock, moved))
    (set : (if moved.routes4_len != 0#usize then Host.set_now mem moved clock else ok moved) = ok after) :
    ticked4 mem host now = ok after := by
  unfold ticked4
  rw [ticked]
  exact (bind_ok _ _).trans set

theorem ticked4_inv {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {host after : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}
    (run : ticked4 mem host now = ok after) :
    ∃ clock moved, Host.tick mem host now = ok (clock, moved) ∧
      (if moved.routes4_len != 0#usize then Host.set_now mem moved clock else ok moved) = ok after := by
  obtain ⟨⟨clock, moved⟩, ticked, set⟩ := Library.bind_ok_inv run
  exact ⟨clock, moved, ticked, set⟩

/-- The octets `d` carry the ICMP message `message` of type `kind`, at least 8 octets long and with
a good checksum, under the header `h`. -/
structure IcmpMessage (kind : U8) (h : fictionet_proto_ip.ipv4.Header) (d message : Slice U8) :
    Prop where
  taken : v4.taken_ingress d = ok (some h)
  sliced : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) d
    { start := h.header_len, «end» := h.total_len } = ok message
  long : 8 ≤ message.length
  checksum : fictionet_codec.checksum.internet message = ok 0#u16
  kind_eq : Slice.index_usize message 0#usize = ok kind

/-- `roomy` has a place for one more owed message: `host` itself, or `host` once the messages that no
longer fit are dropped. -/
def EchoRoom (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64)
    (roomy : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop :=
  (host.icmp.len >= host.icmp.count ∧ Host.settle_owed mem host now = ok roomy ∧
    ¬ roomy.icmp.len >= roomy.icmp.count) ∨
  (¬ host.icmp.len >= host.icmp.count ∧ roomy = host)

/-- The hosts `v4.icmp` can leave. -/
inductive IcmpRan (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) (d : Slice U8) :
    Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 → Prop
  /-- No datagram for this host. -/
  | undecoded : IcmpRan mem host now d host
  /-- A message that only moves the clock. -/
  | clocked {after} (ticked : ticked4 mem host now = ok after) : IcmpRan mem host now d after
  /-- An Echo Request that is not taken: no place is free. -/
  | left {h message after} (is : IcmpMessage 8#u8 h d message)
      (full : host.icmp.len >= host.icmp.count) (settled : Host.settle_owed mem host now = ok after)
      (still : after.icmp.len >= after.icmp.count) : IcmpRan mem host now d after
  /-- An Echo Request answered. -/
  | echo {h message request roomy ready after} (is : IcmpMessage 8#u8 h d message)
      (room : EchoRoom mem host now roomy) (ticked : ticked4 mem roomy now = ok ready)
      (answered : v4.echo mem ready h request d = ok after) : IcmpRan mem host now d after
  /-- A Redirect followed, whatever is owed. -/
  | redirect {h message ready after} (is : IcmpMessage 5#u8 h d message)
      (ticked : ticked4 mem host now = ok ready)
      (followed : v4.handle_redirect mem ready h.source message = ok after) :
      IcmpRan mem host now d after

private theorem echo_ran {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {host after : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}
    {h : fictionet_proto_ip.ipv4.Header} {message p : Slice U8} {answer : Answer}
    (run : echoAnswered mem now h message p host = ok (answer, after)) :
    ∃ ready request, ticked4 mem host now = ok ready ∧ v4.echo mem ready h request p = ok after := by
  unfold echoAnswered at run
  obtain ⟨⟨_, _⟩, ticks, run⟩ := Library.bind_ok_inv run
  obtain ⟨ready, set, run⟩ := Library.bind_ok_inv run
  iterate 6 obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, answered, run⟩ := Library.bind_ok_inv run
  cases (Library.ok_pair_inj run).2
  exact ⟨ready, _, ticked4_of ticks set, answered⟩

/-- What a run of `v4.icmp` leaves, for any octets. -/
theorem icmp_ran {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {host after : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64} {arrived : v4.Arrived}
    {d : Slice U8} {answer : Answer} (run : v4.icmp mem host now arrived d = ok (answer, after)) :
    IcmpRan mem host now d after := by
  unfold v4.icmp at run
  obtain ⟨parsed, taken, run⟩ := Library.bind_ok_inv run
  cases parsed with
  | none => cases (Library.ok_pair_inj run).2; exact .undecoded
  | some h =>
    obtain ⟨message, sliced, run⟩ := Library.bind_ok_inv run
    obtain ⟨sum, checksum, run⟩ := Library.bind_ok_inv run
    split at run
    · obtain ⟨⟨_, _⟩, ticks, run⟩ := Library.bind_ok_inv run
      refine .clocked (ticked4_of ticks ?_)
      simp only [Std.uncurry_apply_pair] at run
      split at run
      · rename_i routed
        obtain ⟨_, set, run⟩ := Library.bind_ok_inv run
        cases (Library.ok_pair_inj run).2
        rw [ite_eq_left routed]; exact set
      · rename_i none_
        cases (Library.ok_pair_inj run).2
        rw [ite_eq_right none_]
    rename_i good
    simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, not_or, not_not] at good
    have long : 8 ≤ message.length := by
      have := good.1
      change ¬ message.length < 8 at this
      omega
    rw [good.2] at checksum
    obtain ⟨kind, kindRun, run⟩ := Library.bind_ok_inv run
    split at run
    · rename_i echo
      rw [echo] at kindRun
      obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
      split at run
      · split at run
        · rename_i full
          obtain ⟨roomy, settled, run⟩ := Library.bind_ok_inv run
          split at run
          · rename_i still
            cases (Library.ok_pair_inj run).2
            exact .left ⟨taken, sliced, long, checksum, kindRun⟩ full settled still
          · rename_i freed
            obtain ⟨_, _, ticked, answered⟩ := echo_ran (message := message) run
            exact .echo ⟨taken, sliced, long, checksum, kindRun⟩ (.inl ⟨full, settled, freed⟩) ticked answered
        · rename_i free
          obtain ⟨_, _, ticked, answered⟩ := echo_ran (message := message) run
          exact .echo ⟨taken, sliced, long, checksum, kindRun⟩ (.inr ⟨free, rfl⟩) ticked answered
      · obtain ⟨⟨_, _⟩, ticks, run⟩ := Library.bind_ok_inv run
        refine .clocked (ticked4_of ticks ?_)
        simp only [Std.uncurry_apply_pair] at run
        split at run
        · rename_i routed
          obtain ⟨_, set, run⟩ := Library.bind_ok_inv run
          cases (Library.ok_pair_inj run).2
          rw [ite_eq_left routed]; exact set
        · rename_i none_
          cases (Library.ok_pair_inj run).2
          rw [ite_eq_right none_]
    · split at run
      · rename_i redirect
        rw [redirect] at kindRun
        obtain ⟨⟨_, _⟩, ticks, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, set, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, followed, run⟩ := Library.bind_ok_inv run
        cases (Library.ok_pair_inj run).2
        exact .redirect ⟨taken, sliced, long, checksum, kindRun⟩ (ticked4_of ticks set) followed
      · obtain ⟨⟨_, _⟩, ticks, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, set, run⟩ := Library.bind_ok_inv run
        have ticked := ticked4_of ticks set
        refine .clocked ?_
        split at run
        · cases (Library.ok_pair_inj run).2; exact ticked
        · obtain ⟨quoted, -, run⟩ := Library.bind_ok_inv run
          cases quoted <;> (cases (Library.ok_pair_inj run).2; exact ticked)

/-- A relation that every step of `v4.icmp` keeps holds from the host before to the host after. -/
theorem IcmpRan.relates {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {host after : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64} {d : Slice U8}
    (ran : IcmpRan mem host now d after)
    {Rel : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 → Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 → Prop}
    (refl : ∀ a, Rel a a) (trans : ∀ {a b c}, Rel a b → Rel b c → Rel a c)
    (ticks : ∀ {a b}, ticked4 mem a now = ok b → Rel a b)
    (settles : ∀ {a b}, Host.settle_owed mem a now = ok b → Rel a b)
    (echoes : ∀ {a b h request}, v4.echo mem a h request d = ok b → Rel a b)
    (redirects : ∀ {a b sender message}, v4.handle_redirect mem a sender message = ok b → Rel a b) :
    Rel host after := by
  cases ran with
  | undecoded => exact refl _
  | clocked ticked => exact ticks ticked
  | left _ _ settled _ => exact settles settled
  | echo _ room ticked answered =>
    have roomy := trans (ticks ticked) (echoes answered)
    rcases room with ⟨_, settled, _⟩ | ⟨_, rfl⟩
    · exact trans (settles settled) roomy
    · exact roomy
  | redirect _ ticked followed => exact trans (ticks ticked) (redirects followed)

end IpEffect
