import StackProofs.Acceptance.WrongRuns

/-! # Frames of the peer, octet by octet

`fromPeer` is an IPv4 packet from 192.0.2.7, port 80, to 192.0.2.1, port 1024, with a TCP segment of
no options and both checksums right. `resets` is a reset that answers a SYN, `accepts` a SYN+ACK, and
`first` a segment with the first four octets of the stream. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

/-- The connection of these runs. -/
abbrev flow : Flow := ⟨here, 1024#u16, there⟩

def oct (n : Nat) : U8 := ⟨BitVec.ofNat 8 n⟩

theorem oct_val (n : Nat) : (oct n).val = n % 256 := by simp [oct, UScalar.val]

def two (n : Nat) : List U8 := [oct (n / 256), oct n]
def four (n : Nat) : List U8 := [oct (n / 16777216), oct (n / 65536), oct (n / 256), oct n]

/-- The number that makes a sum of 16-bit words zero in one's complement (RFC 1071). -/
def check (sum : Nat) : Nat := 65535 - sum % 65535

def bothEnds : List U8 := [192#u8, 0#u8, 2#u8, 7#u8, 192#u8, 0#u8, 2#u8, 1#u8]

def ipHead (length sum : Nat) : List U8 :=
  [0x45#u8, 0#u8] ++ two length ++ [0#u8, 0#u8, 0#u8, 0#u8, 64#u8, 6#u8] ++ two sum ++ bothEnds

def segment (seq ack : Nat) (flags : U8) (sum : Nat) (data : List U8) : List U8 :=
  two 80 ++ two 1024 ++ four seq ++ four ack ++ [0x50#u8, flags] ++ two 8192 ++ two sum ++ [0#u8, 0#u8] ++ data

def fromPeer (seq ack : Nat) (flags : U8) (data : List U8) : List U8 :=
  ipHead (40 + data.length) (check (sum16 (ipHead (40 + data.length) 0))) ++
    segment seq ack flags (check (sum16 bothEnds + 6 + (20 + data.length) + sum16 (segment seq ack flags 0 data))) data

def four_ : List U8 := [1#u8, 2#u8, 3#u8, 4#u8]

def resets (seq : Nat) : List U8 := fromPeer 0 ((seq + 1) % 2 ^ 32) 0x14#u8 []
def accepts (seq : Nat) : List U8 := fromPeer 5000 ((seq + 1) % 2 ^ 32) 0x12#u8 []
def first (seq : Nat) : List U8 := fromPeer 5001 ((seq + 1) % 2 ^ 32) 0x18#u8 four_

theorem resets_length (seq : Nat) : (resets seq).length = 40 := by
  simp [resets, fromPeer, ipHead, segment, two, four, bothEnds]
theorem accepts_length (seq : Nat) : (accepts seq).length = 40 := by
  simp [accepts, fromPeer, ipHead, segment, two, four, bothEnds]
theorem first_length (seq : Nat) : (first seq).length = 44 := by
  simp [first, fromPeer, ipHead, segment, two, four, bothEnds, four_]

theorem check_sum (sum : Nat) : (sum + ((oct (check sum / 256)).val * 256 + (oct (check sum)).val)) % 65535 = 0 := by
  rw [oct_val, oct_val]; unfold check; omega

theorem sum_append (b : List U8) : ∀ a : List U8, a.length % 2 = 0 → sum16 (a ++ b) = sum16 a + sum16 b
  | [], _ => by simp [sum16]
  | [_], odd => by simp at odd
  | x :: y :: rest, even => by
    have := sum_append b rest (by simp at even; omega)
    simp only [List.cons_append, sum16, this]
    omega

theorem segment_sum (seq ack : Nat) (flags : U8) (sum : Nat) (data : List U8) :
    sum16 (segment seq ack flags sum data) = sum16 (segment seq ack flags 0 data) + sum16 (two sum) := by
  have split : ∀ n, sum16 (segment seq ack flags n data) =
      sum16 (two 80 ++ two 1024 ++ four seq ++ four ack ++ [0x50#u8, flags] ++ two 8192) + sum16 (two n) + sum16 ([0#u8, 0#u8] ++ data) := by
    intro n
    rw [segment, List.append_assoc _ _ data, sum_append _ _ (by simp [two, four]), sum_append _ _ (by simp [two, four])]
  rw [split sum, split 0, show sum16 (two 0) = 0 from rfl]
  omega

theorem tcp_check (seq ack : Nat) (flags : U8) (data : List U8) :
    let frame := fromPeer seq ack flags data
    (sum16 ((frame.drop 12).take 8) + 6 + (frame.length - 20) + sum16 (frame.drop 20)) % 65535 = 0 := by
  intro frame
  have after : frame.drop 20 = segment seq ack flags
      (check (sum16 bothEnds + 6 + (20 + data.length) + sum16 (segment seq ack flags 0 data))) data :=
    List.drop_left' (by simp [ipHead, two, bothEnds])
  have length : frame.length = 20 + (20 + data.length) := by
    simp [frame, fromPeer, ipHead, segment, two, four, bothEnds]; omega
  have address : (frame.drop 12).take 8 = bothEnds := by simp [frame, fromPeer, ipHead, two, bothEnds]
  have sum := check_sum (sum16 bothEnds + 6 + (20 + data.length) + sum16 (segment seq ack flags 0 data))
  have word_ : ∀ n, sum16 (two n) = (oct (n / 256)).val * 256 + (oct n).val := fun n => by simp [two, sum16]
  rw [after, segment_sum, length, address, Nat.add_sub_cancel_left, word_]
  refine Eq.trans (congrArg (· % 65535) ?_) sum
  exact (Nat.add_assoc _ _ _).symm

theorem resets_syn (seq : Nat) : ResetsSyn flow seq (resets seq) := by
  refine ⟨⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, tcp_check 0 _ _ []⟩, ?_, ?_, ?_⟩ <;>
    simp [resets, fromPeer, ipHead, segment, two, four, bothEnds, octet, word, long, sum16, check, oct_val, octetsOf]
  omega

theorem accepts_syn (seq : Nat) : AnswersSyn flow seq 5000 (accepts seq) := by
  refine ⟨⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, tcp_check 5000 _ _ []⟩, accepts_length seq, ?_, ?_, ?_, ?_⟩ <;>
    simp [accepts, fromPeer, ipHead, segment, two, four, bothEnds, octet, word, long, sum16, check, oct_val, octetsOf]
  omega

theorem first_octets (seq : Nat) : FirstOctets flow seq 5000 8192 (first seq) := by
  refine ⟨⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, tcp_check 5001 _ _ four_⟩, ?_, .inr ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [first, fromPeer, ipHead, segment, two, four, four_, bothEnds, octet, word, long, sum16, check, oct_val, octetsOf]
  omega

theorem first_data (seq : Nat) : (first seq).drop 40 = four_ := by
  simp [first, fromPeer, ipHead, segment, two, four, bothEnds, four_]

/-! ## The window of a SYN -/

/-- The packet has a header without options and one of TCP. -/
def Shaped (frame : List U8) : Prop := octet frame 0 = 69 ∧ 40 ≤ frame.length

instance (frame : List U8) : Decidable (Shaped frame) := inferInstanceAs (Decidable (_ ∧ _))

/-- The packet with a window of 8192 octets, which is what the stack offers in these runs. -/
def with8192 (frame : List U8) : List U8 :=
  if Shaped frame then frame.take 34 ++ ([32#u8, 0#u8] ++ frame.drop 36) else []

def seqOf (frame : List U8) : Nat := long (segmentIn false (packetIn .Ip frame)) 4

theorem with8192_octet {frame : List U8} (shaped : Shaped frame) (i : Nat) (not_ : i ≠ 34 ∧ i ≠ 35) :
    octet (with8192 frame) i = octet frame i := by
  have long_ := shaped.2
  unfold octet with8192
  rw [ite_eq_left shaped]
  have len : (frame.take 34).length = 34 := by rw [List.length_take]; omega
  by_cases low : i < 34
  · rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt low]
  · rw [List.getElem?_append_right (by omega), len, List.getElem?_append_right (by simp; omega), List.getElem?_drop]
    congr 3
    simp; omega

theorem with8192_take {frame : List U8} (shaped : Shaped frame) (a b : Nat) (low : a + b ≤ 34) :
    ((with8192 frame).drop a).take b = (frame.drop a).take b := by
  have long_ := shaped.2
  unfold with8192
  rw [ite_eq_left shaped, List.take_drop, List.take_drop,
    List.take_append_of_le_length (by rw [List.length_take]; omega), List.take_take, Nat.min_eq_left low]

theorem octet_drop (frame : List U8) (a i : Nat) : octet (frame.drop a) i = octet frame (a + i) := by
  unfold octet; rw [List.getElem?_drop]

theorem with8192_syn {frame : List U8} (shaped : Shaped frame) (seq : Nat) :
    CarriesSyn .Ip (with8192 frame) flow seq ↔ CarriesSyn .Ip frame flow seq := by
  unfold CarriesSyn
  simp only [show isV6 flow.remote.address = false from rfl, packetIn, linkHeader, List.drop_zero, segmentIn, typeIs,
    Bool.false_eq_true, ite_false, true_and, word, long, octet_drop, with8192_octet shaped 0 (by decide),
    with8192_octet shaped 9 (by decide), with8192_take shaped 12 4 (by decide), with8192_take shaped 16 4 (by decide)]
  rw [shaped.1]
  simp only [show 69 % 16 * 4 = 20 from rfl, Nat.reduceAdd, with8192_octet shaped 20 (by decide), with8192_octet shaped 21 (by decide),
    with8192_octet shaped 22 (by decide), with8192_octet shaped 23 (by decide), with8192_octet shaped 24 (by decide),
    with8192_octet shaped 25 (by decide), with8192_octet shaped 26 (by decide), with8192_octet shaped 27 (by decide),
    with8192_octet shaped 33 (by decide)]

theorem with8192_window {frame : List U8} (shaped : Shaped frame) :
    word (segmentIn false (packetIn .Ip (with8192 frame))) 14 = 8192 := by
  have long_ := shaped.2
  simp only [packetIn, linkHeader, List.drop_zero, segmentIn, Bool.false_eq_true, ite_false, word, octet_drop,
    with8192_octet shaped 0 (by decide)]
  rw [shaped.1, show 69 % 16 * 4 + 14 = 34 from rfl, show 69 % 16 * 4 + (14 + 1) = 35 from rfl]
  have len : (frame.take 34).length = 34 := by rw [List.length_take]; omega
  have hi : (with8192 frame)[34]? = some 32#u8 := by
    unfold with8192
    rw [ite_eq_left shaped, List.getElem?_append_right (Nat.le_of_eq len), len]; rfl
  have lo : (with8192 frame)[35]? = some 0#u8 := by
    unfold with8192
    rw [ite_eq_left shaped, List.getElem?_append_right (by rw [len]; decide), len]; rfl
  unfold octet
  rw [hi, lo]
  rfl

theorem with8192_shaped {frame : List U8} {seq : Nat} (syn : CarriesSyn .Ip (with8192 frame) flow seq) : Shaped frame := by
  by_contra not_
  have version := syn.1
  rw [show isV6 flow.remote.address = false from rfl] at version
  have version : octet (packetIn .Ip (with8192 frame)) 0 / 16 = 4 := version.2.1
  unfold with8192 at version
  rw [ite_eq_right not_] at version
  cases version

end StackAccept
