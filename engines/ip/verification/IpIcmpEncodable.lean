import IpEngineSpec
import IpIcmpResponder

/-! # Every ICMP message the engine queues has exactly one encoding

`Transition.emitIcmpNoRoute` refuses the head of the ICMP queue with the
request whose payload is an encoding of the message (`IcmpEncoded`), and the
sending transitions send such an encoding. Two facts make that refusal
always available and fully determined:

* `reachable_encodable`: in every state the engine reaches from its start,
  every waiting ICMP message has an encoding. The messages are the Echo
  Replies of `echoReply4`/`echoReply6` and the errors of `errorMessage`
  (`ErrorAction.send`); the errors come from reports whose IPv4 codes fit
  their octet (`Report.Coded`), which every report the engine makes does.
* `icmpEncoded_unique`: a message of a kind the engine queues has at most
  one encoding. `IcmpEncoded` fixes the checksum and the octets the RFCs
  reserve (RFC 792; RFC 1191 4; RFC 4443 3.1, 3.2, 3.3), and the message
  fixes the rest.

With both, `emitIcmp` on a head that has no route has exactly one result. -/

namespace IpSpec.Interface

open FictionetSpec.Ip (byteAt be16 be32 slice natBytes overwrite toWire Icmp4Message Icmp6Message)

/-! ## An encoding from its octets -/

/-- The octets a message decodes to (`icmp4Message`/`icmp6Message`) with
the checksum octets 2 and 3 set to anything. -/
theorem icmp4Message_sum (x0 x1 a b c d : UInt8) (rest : List UInt8) :
    icmp4Message (x0 :: x1 :: a :: b :: rest) = icmp4Message (x0 :: x1 :: c :: d :: rest) := rfl

theorem icmp6Message_sum (x0 x1 a b c d : UInt8) (rest : List UInt8) :
    icmp6Message (x0 :: x1 :: a :: b :: rest) = icmp6Message (x0 :: x1 :: c :: d :: rest) := rfl

/-- The reserved-octet part of `IcmpEncoded`. -/
def Reserved (ipv6 : Bool) (payload : List UInt8) : Prop :=
  if ipv6 then
    (byteAt payload 0 = 2 → byteAt payload 1 = 0) ∧
    (byteAt payload 0 = 1 ∨ byteAt payload 0 = 3 → be32 payload 4 = 0)
  else
    (byteAt payload 0 = 3 →
      if byteAt payload 1 = 4 then be16 payload 4 = 0 else be32 payload 4 = 0) ∧
    (byteAt payload 0 = 11 → be32 payload 4 = 0) ∧
    (byteAt payload 0 = 12 → slice payload 5 3 = [0, 0, 0])

theorem reserved_sum (ipv6 : Bool) (x0 x1 a b c d : UInt8) (rest : List UInt8) :
    Reserved ipv6 (x0 :: x1 :: a :: b :: rest) ↔ Reserved ipv6 (x0 :: x1 :: c :: d :: rest) :=
  Iff.rfl

/-- What the message decodes to, by family. -/
def Decodes (o : IcmpOutgoing) (payload : List UInt8) : Prop :=
  match o.message with
  | .v4 message => icmp4Message payload = message
  | .v6 message => icmp6Message payload = message

theorem decodes_sum (o : IcmpOutgoing) (x0 x1 a b c d : UInt8) (rest : List UInt8) :
    Decodes o (x0 :: x1 :: a :: b :: rest) ↔ Decodes o (x0 :: x1 :: c :: d :: rest) := by
  unfold Decodes
  cases o.message <;> simp only [icmp4Message_sum x0 x1 a b c d, icmp6Message_sum x0 x1 a b c d]

/-- The control the checksum of an outgoing message is computed over. -/
def control (o : IcmpOutgoing) (payload : List UInt8) : Control :=
  ⟨o.ipv6, o.source, o.destination, o.hopLimit, false, [], none, payload⟩

/-- The checksum a sender writes into a message whose other octets are
`x0 x1 _ _ rest`. -/
def sumOf (o : IcmpOutgoing) (x0 x1 : UInt8) (rest : List UInt8) : Nat :=
  Wire.internetChecksum (toWire (control o (x0 :: x1 :: 0 :: 0 :: rest)).checksumBytes)

/-- The encoding with octets `x0 x1 _ _ rest` and the checksum written. -/
def encodeWith (o : IcmpOutgoing) (x0 x1 : UInt8) (rest : List UInt8) : List UInt8 :=
  x0 :: x1 :: UInt8.ofNat (sumOf o x0 x1 rest / 256) :: UInt8.ofNat (sumOf o x0 x1 rest % 256) ::
    rest

/-- `IcmpEncoded` is: long enough, decodes to the message, carries the
checksum, keeps the reserved octets. -/
theorem icmpEncoded_iff (o : IcmpOutgoing) (payload : List UInt8) :
    IcmpEncoded o payload ↔ 8 ≤ payload.length ∧ Decodes o payload ∧
      be16 payload 2 = Wire.internetChecksum
        (toWire (control o (overwrite payload 2 [0, 0])).checksumBytes) ∧
      Reserved o.ipv6 payload := by
  unfold IcmpEncoded Decodes Reserved control
  rfl

/-- A message has an encoding when its octets other than the checksum
decode to it and keep the reserved octets. -/
theorem encoded_of_octets (o : IcmpOutgoing) (x0 x1 : UInt8) (rest : List UInt8)
    (long : 4 ≤ rest.length) (decodes : Decodes o (x0 :: x1 :: 0 :: 0 :: rest))
    (reserved : Reserved o.ipv6 (x0 :: x1 :: 0 :: 0 :: rest)) :
    IcmpEncoded o (encodeWith o x0 x1 rest) := by
  rw [icmpEncoded_iff]
  have small : sumOf o x0 x1 rest < 65536 := by
    unfold sumOf Wire.internetChecksum; omega
  refine ⟨by simp [encodeWith]; omega, (decodes_sum o _ _ _ _ _ _ _).mp decodes, ?_,
    (reserved_sum _ _ _ _ _ _ _ _).mp reserved⟩
  have zero : overwrite (encodeWith o x0 x1 rest) 2 [0, 0] = x0 :: x1 :: 0 :: 0 :: rest := by
    simp [overwrite, encodeWith]
  rw [zero, be16_eq]
  change byteAt (encodeWith o x0 x1 rest) 2 * 256 + byteAt (encodeWith o x0 x1 rest) 3 =
    sumOf o x0 x1 rest
  simp only [encodeWith, byteAt, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
    Option.getD_some, UInt8.toNat_ofNat']
  omega

/-! ## The messages the engine queues have encodings -/

/-- A 16-bit and a 32-bit field, most significant octet first. -/
def octets16 (v : Nat) : List UInt8 := [UInt8.ofNat (v / 256), UInt8.ofNat v]

def octets32 (v : Nat) : List UInt8 :=
  [UInt8.ofNat (v / 16777216), UInt8.ofNat (v / 65536), UInt8.ofNat (v / 256), UInt8.ofNat v]

theorem bv8 (x : Nat) : BitVec.ofNat 8 (x % 256) = BitVec.ofNat 8 x :=
  BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat]; omega)

theorem bv16 (v : BitVec 16) : BitVec.ofNat 16 (v.toNat / 256 % 256 * 256 + v.toNat % 256) = v := by
  have := v.isLt
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  omega

theorem bv32 (x : Nat) :
    BitVec.ofNat 32 ((((x / 16777216 % 256) * 256 + x / 65536 % 256) * 256 + x / 256 % 256) * 256 +
      x % 256) = BitVec.ofNat 32 x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  omega

/-- An Echo Reply with code 0 (RFC 792; RFC 4443 4.2), the kind
`echoReply4` and `echoReply6` queue, has an encoding. -/
theorem echoReply_encodable (o : IcmpOutgoing) (id sq : BitVec 16) (data : List UInt8)
    (msg : o.message = .v4 (.echoReply 0 id sq data) ∨ o.message = .v6 (.echoReply 0 id sq data)) :
    ∃ p, IcmpEncoded o p := by
  rcases msg with msg | msg
  · have v4 : o.ipv6 = false := by simp [IcmpOutgoing.ipv6, msg]
    refine ⟨_, encoded_of_octets o 0 0 (octets16 id.toNat ++ octets16 sq.toNat ++ data)
      (by simp [octets16]) ?_ ?_⟩
    · unfold Decodes; rw [msg]
      simp [icmp4Message, octets16, byteAt, be16_eq, UInt8.toNat_ofNat', bv16]
    · rw [v4]; simp [Reserved, byteAt]
  · have v6 : o.ipv6 = true := by simp [IcmpOutgoing.ipv6, msg]
    refine ⟨_, encoded_of_octets o 129 0 (octets16 id.toNat ++ octets16 sq.toNat ++ data)
      (by simp [octets16]) ?_ ?_⟩
    · unfold Decodes; rw [msg]
      simp [icmp6Message, octets16, byteAt, be16_eq, UInt8.toNat_ofNat', bv16]
    · rw [v6]; simp [Reserved, byteAt]

/-- A report whose ICMP message has an encoding: an IPv6 report, or an IPv4
one whose code fits its octet (so code 4, Fragmentation Needed, is told
apart by its octet, RFC 1191 4). Every report the engine makes is coded. -/
def _root_.IpSpec.Report.Coded (r : Report) : Prop := r.ipv6 = true ∨ r.code < 256

/-- The error message of a coded report has an encoding, whatever the quote. -/
theorem errorMessage_encodable (o : IcmpOutgoing) (r : Report) (quote : List UInt8)
    (coded : r.Coded) (msg : o.message = errorMessage r quote) : ∃ p, IcmpEncoded o p := by
  unfold errorMessage at msg
  cases v : r.ipv6 with
  | true =>
    simp only [v, ite_true] at msg
    have v6 : o.ipv6 = true := by simp [IcmpOutgoing.ipv6, msg]
    split at msg
    · refine ⟨_, encoded_of_octets o 1 (UInt8.ofNat r.code) ([0, 0, 0, 0] ++ quote)
        (by simp) ?_ ?_⟩
      · unfold Decodes; rw [msg]
        simp [icmp6Message, byteAt, UInt8.toNat_ofNat', bv8]
      · rw [v6]; simp [Reserved, byteAt, be32_eq]
    · refine ⟨_, encoded_of_octets o 2 0 (octets32 r.pointer ++ quote) (by simp [octets32]) ?_ ?_⟩
      · unfold Decodes; rw [msg]
        simp [icmp6Message, octets32, byteAt, be32_eq, UInt8.toNat_ofNat', bv32]
      · rw [v6]; simp [Reserved, byteAt]
    · refine ⟨_, encoded_of_octets o 3 (UInt8.ofNat r.code) ([0, 0, 0, 0] ++ quote)
        (by simp) ?_ ?_⟩
      · unfold Decodes; rw [msg]
        simp [icmp6Message, byteAt, UInt8.toNat_ofNat', bv8]
      · rw [v6]; simp [Reserved, byteAt, be32_eq]
    · refine ⟨_, encoded_of_octets o 4 (UInt8.ofNat r.code) (octets32 r.pointer ++ quote)
        (by simp [octets32]) ?_ ?_⟩
      · unfold Decodes; rw [msg]
        simp [icmp6Message, octets32, byteAt, be32_eq, UInt8.toNat_ofNat', bv32, bv8]
      · rw [v6]; simp [Reserved, byteAt]
  | false =>
    simp only [v, Bool.false_eq_true, ite_false] at msg
    have v4 : o.ipv6 = false := by simp [IcmpOutgoing.ipv6, msg]
    have small : r.code < 256 := by
      rcases coded with c | c
      · rw [v] at c; cases c
      · exact c
    split at msg
    · by_cases c4 : r.code = 4
      · refine ⟨_, encoded_of_octets o 3 4 ([0, 0] ++ octets16 r.pointer ++ quote)
          (by simp [octets16]) ?_ ?_⟩
        · unfold Decodes; rw [msg]
          simp [icmp4Message, octets16, byteAt, be16_eq, UInt8.toNat_ofNat', c4]
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_ofNat]
          omega
        · rw [v4]; simp [Reserved, byteAt, be16_eq]
      · refine ⟨_, encoded_of_octets o 3 (UInt8.ofNat r.code) ([0, 0, 0, 0] ++ quote)
          (by simp) ?_ ?_⟩
        · unfold Decodes; rw [msg]
          simp [icmp4Message, byteAt, UInt8.toNat_ofNat', Nat.mod_eq_of_lt small, c4]
        · rw [v4]; simp [Reserved, byteAt, be32_eq, Nat.mod_eq_of_lt small, c4]
    · refine ⟨_, encoded_of_octets o 11 (UInt8.ofNat r.code) ([0, 0, 0, 0] ++ quote)
        (by simp) ?_ ?_⟩
      · unfold Decodes; rw [msg]
        simp [icmp4Message, byteAt, UInt8.toNat_ofNat', bv8]
      · rw [v4]; simp [Reserved, byteAt, be32_eq]
    · refine ⟨_, encoded_of_octets o 12 (UInt8.ofNat r.code)
        ([UInt8.ofNat r.pointer, 0, 0, 0] ++ quote) (by simp) ?_ ?_⟩
      · unfold Decodes; rw [msg]
        simp [icmp4Message, byteAt, UInt8.toNat_ofNat', bv8]
      · rw [v4]; simp [Reserved, byteAt, slice]

/-- The kinds of ICMP message the engine queues: IPv4 Echo Reply,
Destination Unreachable, Time Exceeded and Parameter Problem (RFC 792,
RFC 1122 3.2.2); ICMPv6 Destination Unreachable, Packet Too Big, Time
Exceeded, Parameter Problem and Echo Reply (RFC 4443 3 and 4). -/
def Queued : IcmpMessage → Prop
  | .v4 (.echoReply ..) | .v4 (.destinationUnreachable ..) | .v4 (.timeExceeded ..)
  | .v4 (.parameterProblem ..) => True
  | .v6 (.destinationUnreachable ..) | .v6 (.packetTooBig ..) | .v6 (.timeExceeded ..)
  | .v6 (.parameterProblem ..) | .v6 (.echoReply ..) => True
  | _ => False

theorem queued_errorMessage (r : Report) (quote : List UInt8) : Queued (errorMessage r quote) := by
  unfold errorMessage
  split
  · split <;> trivial
  · split <;> trivial

/-! ## The invariant over every reachable state -/

/-- Every waiting ICMP message has an encoding, and every waiting report is
coded. -/
structure IcmpReady (s : Machine) : Prop where
  encodable : ∀ o ∈ s.icmpTransmitted, Queued o.message ∧ ∃ p, IcmpEncoded o p
  coded : ∀ r ∈ s.errors, r.Coded

/-- A step that leaves the ICMP queue as it was and adds only coded reports. -/
def Grows (s s' : Machine) : Prop :=
  s'.icmpTransmitted = s.icmpTransmitted ∧ ∀ r ∈ s'.errors, r ∈ s.errors ∨ r.Coded

theorem grows_same {s s' : Machine} (i : s'.icmpTransmitted = s.icmpTransmitted)
    (e : s'.errors = s.errors) : Grows s s' :=
  ⟨i, fun _ h => .inl (e ▸ h)⟩

theorem grows_trans {s s1 s2 : Machine} (g1 : Grows s s1) (g2 : Grows s1 s2) : Grows s s2 :=
  ⟨g2.1.trans g1.1, fun r h => (g2.2 r h).elim (fun m => g1.2 r m) .inr⟩

theorem grows_report {s : Machine} {r : Report} (c : r.Coded) (a : Bool) : Grows s (s.report a r) := by
  unfold Machine.report
  split
  · refine ⟨rfl, fun x h => ?_⟩
    rcases List.mem_append.mp h with h | h
    · exact .inl h
    · rw [List.mem_singleton.mp h]; exact .inr c
  · exact grows_same rfl rfl

theorem IcmpReady.grows {s s' : Machine} (r : IcmpReady s) (g : Grows s s') : IcmpReady s' :=
  ⟨fun o h => r.encodable o (g.1 ▸ h), fun x h => (g.2 x h).elim (r.coded x) id⟩

/-- Leaves the ICMP queue and the reports as they were, or adds one coded
report (every report a receive step makes: `unreachable4`, `problem4`,
`routeFailed4`, `problem6`). -/
macro "grows" : tactic => `(tactic| first
  | exact grows_same rfl rfl
  | exact grows_report (by simp [IpSpec.Report.Coded, unreachable4, problem4, routeFailed4,
      problem6]) _
  | exact grows_trans (grows_report (by simp [IpSpec.Report.Coded, unreachable4, problem4,
      routeFailed4, problem6]) _) (grows_same rfl rfl))

theorem dispatch4_grows {cfg h payload fr rp inv} {s s' : Machine}
    (d : Dispatch4 cfg h payload fr rp inv s s') : Grows s s' := by
  cases d <;> grows

theorem dispatch6_grows {cfg p limit protocol position fragmented linkGroup} {s s' : Machine}
    (d : Dispatch6 cfg p limit protocol position fragmented linkGroup s s') : Grows s s' := by
  cases d <;> grows

theorem receive4_grows {cfg : Config} {s s' : Machine} {p : List UInt8} {b : LinkCast}
    (h : Receive4 cfg s p b s') : Grows s s' := by
  cases h with
  | whole s1 _ _ _ _ _ _ _ flush dispatch =>
    rcases flush with e | ⟨_, e⟩ <;> subst e
    · exact dispatch4_grows dispatch
    · exact grows_trans (s1 := s.put _ none) (grows_same rfl rfl) (dispatch4_grows dispatch)
  | finish =>
    rename_i dispatch
    exact grows_trans (s1 := s.put _ none) (grows_same rfl rfl) (dispatch4_grows dispatch)
  | _ => grows

theorem receive6_grows {cfg : Config} {s s' : Machine} {p : List UInt8}
    {limit nh position field : Nat} {first lm fragmented : Bool}
    (h : Receive6 cfg s p limit nh position field first lm fragmented s') : Grows s s' := by
  induction h with
  | upper => rename_i dispatch; exact dispatch6_grows dispatch
  | atomic => rename_i ih; exact ih
  | finish => rename_i ih; exact grows_trans (s1 := Machine.put _ _ none) (grows_same rfl rfl) ih
  | _ => grows

/-- The echo and error replies an ICMP drain queues have encodings: the
drain keeps `IcmpReady`. -/
theorem icmpDrain_ready {cfg : Config} {s s' : Machine} (h : IcmpDrain cfg s s')
    (r : IcmpReady s) : IcmpReady s' := by
  induction h with
  | done => exact r
  | control s after c rest effect head action drain ih =>
    apply ih
    refine ⟨fun o ho => ?_, fun x hx => r.coded x hx⟩
    simp only [IcmpEffect.apply, List.mem_append] at ho
    rcases ho with ho | ho
    · exact r.encodable o ho
    · cases action with
      | echo4 code id sq data source =>
        simp only [List.mem_singleton] at ho
        subst ho
        exact ⟨trivial, echoReply_encodable _ id sq _ (.inl rfl)⟩
      | echo6 code id sq data source =>
        simp only [List.mem_singleton] at ho
        subst ho
        exact ⟨trivial, echoReply_encodable _ id sq _ (.inr rfl)⟩
      | error4 => simp [reportReceived] at ho; split at ho <;> simp at ho
      | error6 => simp [reportReceived] at ho; split at ho <;> simp at ho
      | _ => simp at ho
  | error s after x rest effect head action drain ih =>
    apply ih
    have cx : x.Coded := r.coded x (by simp [head])
    refine ⟨fun o ho => ?_, fun y hy => ?_⟩
    · simp only [IcmpEffect.apply, List.mem_append] at ho
      rcases ho with ho | ho
      · exact r.encodable o ho
      · cases action with
        | send source quote =>
          simp only [List.mem_singleton] at ho
          subst ho
          exact ⟨queued_errorMessage x quote, errorMessage_encodable _ x quote cx rfl⟩
        | _ => simp at ho
    · simp only [IcmpEffect.apply] at hy
      exact r.coded y (by simp [head, hy])

theorem start_ready (cfg : Config) (now : Nat) : IcmpReady (start cfg now) :=
  ⟨by simp [start], by simp [start]⟩

/-- Every transition keeps `IcmpReady`. -/
theorem transition_ready {cfg : Config} {s s' : Machine} {m : Message}
    (h : Transition cfg s m s') (r : IcmpReady s) : IcmpReady s' := by
  cases h with
  | packet4 _ _ _ _ receive handled =>
    exact icmpDrain_ready handled (r.grows (receive4_grows receive))
  | packet6 _ _ _ _ _ _ receive handled =>
    exact icmpDrain_ready handled (r.grows (receive6_grows receive))
  | tick _ _ _ handled =>
    refine icmpDrain_ready handled (r.grows ⟨rfl, fun x hx => ?_⟩)
    simp only [Machine.tick_eq, List.mem_append, List.mem_filterMap] at hx
    rcases hx with hx | ⟨e, -, he⟩
    · exact .inl hx
    · refine .inr ?_
      unfold expiryReport at he
      split at he
      · cases he
      · split at he
        · split at he
          · cases he
            unfold timeExceeded
            split <;> simp [IpSpec.Report.Coded]
          · cases he
        · cases he
  | portUnreachable4 _ _ _ d i _ _ handled =>
    refine icmpDrain_ready handled (r.grows (grows_trans (s1 := s.forgetDelivery i)
      (grows_same rfl rfl) (grows_report ?_ _)))
    simp [IpSpec.Report.Coded]
  | portUnreachable6 _ _ _ d i _ _ handled =>
    refine icmpDrain_ready handled (r.grows (grows_trans (s1 := s.forgetDelivery i)
      (grows_same rfl rfl) (grows_report ?_ _)))
    simp [IpSpec.Report.Coded]
  | emitIcmp4 _ rest _ _ _ _ head =>
    exact ⟨fun o ho => r.encodable o (by rw [head]; exact List.mem_cons_of_mem _ ho), r.coded⟩
  | emitIcmp4Fragments _ rest _ _ _ _ _ head =>
    exact ⟨fun o ho => r.encodable o (by rw [head]; exact List.mem_cons_of_mem _ ho), r.coded⟩
  | emitIcmp6 _ rest _ _ _ _ head =>
    exact ⟨fun o ho => r.encodable o (by rw [head]; exact List.mem_cons_of_mem _ ho), r.coded⟩
  | emitIcmp6Fragments _ rest _ _ _ _ _ head =>
    exact ⟨fun o ho => r.encodable o (by rw [head]; exact List.mem_cons_of_mem _ ho), r.coded⟩
  | emitIcmpNoRoute _ rest _ head =>
    exact ⟨fun o ho => r.encodable o (by rw [head]; exact List.mem_cons_of_mem _ ho), r.coded⟩
  | emitIcmpTooMany _ rest _ _ _ head =>
    exact ⟨fun o ho => r.encodable o (by rw [head]; exact List.mem_cons_of_mem _ ho), r.coded⟩
  | emitIcmpTooLarge _ rest _ _ _ head =>
    exact ⟨fun o ho => r.encodable o (by rw [head]; exact List.mem_cons_of_mem _ ho), r.coded⟩
  | _ => exact r.grows (grows_same rfl rfl)

/-- `IcmpReady` holds in every state a run reaches from one where it holds. -/
theorem run_ready {cfg : Config} {s s' : Machine} (run : Run cfg s s') (r : IcmpReady s) :
    IcmpReady s' := by
  induction run with
  | refl => exact r
  | step _ _ next ih => exact transition_ready next ih

/-- Every state the engine reaches from its start: every waiting ICMP message
has an encoding. -/
theorem reachable_encodable {cfg : Config} {now : Nat} {s : Machine} (run : Run cfg (start cfg now) s) :
    ∀ o ∈ s.icmpTransmitted, ∃ payload, IcmpEncoded o payload :=
  fun o h => ((run_ready run (start_ready cfg now)).encodable o h).2

/-- Every state the engine reaches from its start: every waiting ICMP message
is of a kind the engine queues. -/
theorem reachable_queued {cfg : Config} {now : Nat} {s : Machine} (run : Run cfg (start cfg now) s) :
    ∀ o ∈ s.icmpTransmitted, Queued o.message :=
  fun o h => ((run_ready run (start_ready cfg now)).encodable o h).1

/-! ## At most one encoding -/

/-- The type octet a decoded message stands for. -/
def kind4 : Icmp4Message → Nat
  | .echoReply .. => 0 | .destinationUnreachable .. => 3 | .sourceQuench .. => 4
  | .redirect .. => 5 | .echo .. => 8 | .timeExceeded .. => 11 | .parameterProblem .. => 12
  | .timestamp .. => 13 | .timestampReply .. => 14 | .informationRequest .. => 15
  | .informationReply .. => 16 | .unknown k _ _ => k.toNat

def kind6 : Icmp6Message → Nat
  | .destinationUnreachable .. => 1 | .packetTooBig .. => 2 | .timeExceeded .. => 3
  | .parameterProblem .. => 4 | .echoRequest .. => 128 | .echoReply .. => 129
  | .otherError k _ _ => k.toNat | .otherInformational k _ _ => k.toNat

theorem kind4_of (b : List UInt8) : kind4 (icmp4Message b) = byteAt b 0 := by
  have := byteAt_lt b 0
  unfold icmp4Message
  split <;> simp [kind4] <;> omega

theorem kind6_of (b : List UInt8) : kind6 (icmp6Message b) = byteAt b 0 := by
  have := byteAt_lt b 0
  unfold icmp6Message
  split <;> (try split) <;> simp [kind6] <;> omega

theorem eight (p : List UInt8) (h : 8 ≤ p.length) :
    ∃ a0 a1 a2 a3 a4 a5 a6 a7 r, p = a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: r := by
  match p, h with
  | a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: r, _ => exact ⟨_, _, _, _, _, _, _, _, _, rfl⟩

/-- Reading a field of a message held as its first eight octets and the rest. -/
macro "octets" : tactic => `(tactic| simp only [byteAt, be16_eq, be32_eq, slice,
  List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.getD_some,
  List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero] at *)

/-- Two encodings of one queued message agree outside the checksum. -/
theorem agree (o : IcmpOutgoing) (queued : Queued o.message)
    (a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) (pr qr : List UInt8)
    (dp : Decodes o (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: pr))
    (dq : Decodes o (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: qr))
    (rp : Reserved o.ipv6 (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: pr))
    (rq : Reserved o.ipv6 (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: qr)) :
    a0 = b0 ∧ a1 = b1 ∧ a4 = b4 ∧ a5 = b5 ∧ a6 = b6 ∧ a7 = b7 ∧ pr = qr := by
  have := a0.toNat_lt; have := a1.toNat_lt; have := a4.toNat_lt; have := a5.toNat_lt
  have := a6.toNat_lt; have := a7.toNat_lt
  have := b0.toNat_lt; have := b1.toNat_lt; have := b4.toNat_lt; have := b5.toNat_lt
  have := b6.toNat_lt; have := b7.toNat_lt
  simp only [← UInt8.toNat_inj]
  unfold Decodes at dp dq
  unfold IcmpOutgoing.ipv6 at rp rq
  cases hm : o.message with
  | v4 m =>
    rw [hm] at dp dq queued rp rq
    simp only [Reserved] at rp rq
    have kp := kind4_of (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: pr)
    have kq := kind4_of (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: qr)
    rw [dp] at kp
    rw [dq] at kq
    unfold icmp4Message at dp dq
    cases m <;> simp only [Queued] at queued <;> simp only [kind4] at kp kq <;> octets <;>
      rw [← kp] at dp rp <;> rw [← kq] at dq rq <;> simp at dp dq rp rq
    · obtain ⟨c1, i1, s1, d1⟩ := dp
      obtain ⟨c2, i2, s2, d2⟩ := dq
      subst c1 i1 s1 d1
      simp only [← BitVec.toNat_inj, BitVec.toNat_ofNat, UInt8.toNat_toBitVec] at c2 i2 s2
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, d2.symm⟩
    · obtain ⟨c1, m1, d1⟩ := dp
      obtain ⟨c2, m2, d2⟩ := dq
      subst c1 m1 d1
      simp only [← BitVec.toNat_inj, UInt8.toNat_toBitVec] at c2
      by_cases f : a1.toNat = 4
      · have g : b1.toNat = 4 := by omega
        simp only [f, g, ite_true, Option.some.injEq, ← BitVec.toNat_inj, BitVec.toNat_ofNat]
          at m2 rp rq
        exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, d2.symm⟩
      · have g : ¬ b1.toNat = 4 := by omega
        simp only [f, g, ite_false] at rp rq
        exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, d2.symm⟩
    · obtain ⟨c1, d1⟩ := dp
      obtain ⟨c2, d2⟩ := dq
      subst c1 d1
      simp only [← BitVec.toNat_inj, UInt8.toNat_toBitVec] at c2
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, d2.symm⟩
    · obtain ⟨c1, p1, d1⟩ := dp
      obtain ⟨c2, p2, d2⟩ := dq
      subst c1 p1 d1
      simp only [← BitVec.toNat_inj, UInt8.toNat_toBitVec] at c2 p2
      obtain ⟨z5, z6, z7⟩ := rp
      obtain ⟨y5, y6, y7⟩ := rq
      subst z5 z6 z7 y5 y6 y7
      exact ⟨by omega, by omega, by omega, rfl, rfl, rfl, d2.symm⟩
  | v6 m =>
    rw [hm] at dp dq queued rp rq
    simp only [Reserved] at rp rq
    have kp := kind6_of (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: pr)
    have kq := kind6_of (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: qr)
    rw [dp] at kp
    rw [dq] at kq
    unfold icmp6Message at dp dq
    cases m <;> simp only [Queued] at queued <;> simp only [kind6] at kp kq <;> octets <;>
      rw [← kp] at dp rp <;> rw [← kq] at dq rq <;> simp at dp dq rp rq
    · obtain ⟨c1, d1⟩ := dp
      obtain ⟨c2, d2⟩ := dq
      subst c1 d1
      simp only [← BitVec.toNat_inj, UInt8.toNat_toBitVec] at c2
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, d2.symm⟩
    · obtain ⟨m1, d1⟩ := dp
      obtain ⟨m2, d2⟩ := dq
      subst m1 d1
      simp only [← BitVec.toNat_inj, BitVec.toNat_ofNat] at m2
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, d2.symm⟩
    · obtain ⟨c1, d1⟩ := dp
      obtain ⟨c2, d2⟩ := dq
      subst c1 d1
      simp only [← BitVec.toNat_inj, UInt8.toNat_toBitVec] at c2
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, d2.symm⟩
    · obtain ⟨c1, p1, d1⟩ := dp
      obtain ⟨c2, p2, d2⟩ := dq
      subst c1 p1 d1
      simp only [← BitVec.toNat_inj, BitVec.toNat_ofNat, UInt8.toNat_toBitVec] at c2 p2
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, d2.symm⟩
    · obtain ⟨c1, i1, s1, d1⟩ := dp
      obtain ⟨c2, i2, s2, d2⟩ := dq
      subst c1 i1 s1 d1
      simp only [← BitVec.toNat_inj, BitVec.toNat_ofNat, UInt8.toNat_toBitVec] at c2 i2 s2
      exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, d2.symm⟩

/-- A message of a kind the engine queues has at most one encoding: the
message fixes every octet but the checksum, and `IcmpEncoded` fixes the
checksum from the others. -/
theorem icmpEncoded_unique {o : IcmpOutgoing} {p q : List UInt8} (queued : Queued o.message)
    (hp : IcmpEncoded o p) (hq : IcmpEncoded o q) : p = q := by
  rw [icmpEncoded_iff] at hp hq
  obtain ⟨lp, dp, sp, rp⟩ := hp
  obtain ⟨lq, dq, sq, rq⟩ := hq
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, pr, rfl⟩ := eight p lp
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, qr, rfl⟩ := eight q lq
  obtain ⟨e0, e1, e4, e5, e6, e7, er⟩ :=
    agree o queued a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 pr qr dp dq rp rq
  subst e0 e1 e4 e5 e6 e7 er
  have zero : ∀ x y : UInt8, overwrite (a0 :: a1 :: x :: y :: a4 :: a5 :: a6 :: a7 :: pr) 2 [0, 0] =
      a0 :: a1 :: 0 :: 0 :: a4 :: a5 :: a6 :: a7 :: pr := fun x y => by simp [overwrite]
  rw [zero] at sp sq
  rw [← sq] at sp
  have := a2.toNat_lt; have := a3.toNat_lt; have := b2.toNat_lt; have := b3.toNat_lt
  simp only [be16_eq, byteAt, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
    Option.getD_some] at sp
  have e2 : a2 = b2 := UInt8.toNat_inj.mp (by omega)
  have e3 : a3 = b3 := UInt8.toNat_inj.mp (by omega)
  rw [e2, e3]

/-! ## The refusal of a message with no route is determined -/

/-- In every state where `IcmpReady` holds, the head of the ICMP queue has
exactly one encoding. -/
theorem ready_head_encoding {s : Machine} (ready : IcmpReady s) {o : IcmpOutgoing}
    {rest : List IcmpOutgoing} (head : s.icmpTransmitted = o :: rest) :
    ∃ payload, IcmpEncoded o payload ∧ ∀ other, IcmpEncoded o other → other = payload := by
  have mem : o ∈ s.icmpTransmitted := by simp [head]
  obtain ⟨queued, payload, enc⟩ := ready.encodable o mem
  exact ⟨payload, enc, fun other h => icmpEncoded_unique queued h enc⟩

/-- `no_route_refused` for every state where `IcmpReady` holds (every state
related to an engine state, `IpRust.Rel.icmpReady`). -/
theorem ready_no_route_refused {cfg : Config} {s : Machine} (ready : IcmpReady s)
    (o : IcmpOutgoing) (rest : List IcmpOutgoing)
    (head : s.icmpTransmitted = o :: rest) (missing : ¬ ∃ hop routes, IcmpRoute cfg s o hop routes) :
    ∃ payload, IcmpEncoded o payload ∧
      Transition cfg s .emitIcmp ({ s with icmpTransmitted := rest }.emit (.refused (o.request payload))) ∧
      ∀ other, IcmpEncoded o other → other = payload := by
  obtain ⟨payload, enc, unique⟩ := ready_head_encoding ready head
  exact ⟨payload, enc, .emitIcmpNoRoute s o rest payload head enc missing, unique⟩

/-- In every state the engine reaches from its start, the head of the ICMP
queue has exactly one encoding. So the no-route refusal
(`Transition.emitIcmpNoRoute`) is always available when no route exists, and
the request it hands up is fixed by the spec. -/
theorem reachable_head_encoding {cfg : Config} {now : Nat} {s : Machine}
    (run : Run cfg (start cfg now) s) {o : IcmpOutgoing} {rest : List IcmpOutgoing}
    (head : s.icmpTransmitted = o :: rest) :
    ∃ payload, IcmpEncoded o payload ∧ ∀ other, IcmpEncoded o other → other = payload :=
  ready_head_encoding (run_ready run (start_ready cfg now)) head

/-- No route for the head of a reachable state's queue: `emitIcmp` refuses
it with the request whose payload is its one encoding, and every admitted
`emitIcmpNoRoute` result is that one. -/
theorem no_route_refused {cfg : Config} {now : Nat} {s : Machine}
    (run : Run cfg (start cfg now) s) (o : IcmpOutgoing) (rest : List IcmpOutgoing)
    (head : s.icmpTransmitted = o :: rest) (missing : ¬ ∃ hop routes, IcmpRoute cfg s o hop routes) :
    ∃ payload, IcmpEncoded o payload ∧
      Transition cfg s .emitIcmp ({ s with icmpTransmitted := rest }.emit (.refused (o.request payload))) ∧
      ∀ other, IcmpEncoded o other → other = payload :=
  ready_no_route_refused (run_ready run (start_ready cfg now)) o rest head missing

#print axioms reachable_encodable
#print axioms reachable_queued
#print axioms icmpEncoded_unique
#print axioms no_route_refused

end IpSpec.Interface
