import IpLayer.Lemmas.Host.OwedSource
import IpLayer.Lemmas.Queue.FragmentOctets
import IpLayer.Lemmas.Queue.Fragmentation4
import IpLayer.Lemmas.Queue.Rehop
import IpLayer.Lemmas.SpecFields.Meaning4
import IpLayer.Top.FrameKey

/-! # The rest of a datagram that has begun to leave

Its frames are later fragments (`Sound.later`), and the frame that goes next of any other message is not (`Sound.first_later`). So a
check that asks which message has begun is `recheckAll` of the frames owed (`rehop_owed`). -/

open IpLayerWire IpLayerQueue IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

/-- A message that the host wrote has a whole header of its version. -/
theorem HostMessage.version {b : List UInt8} (own : HostMessage b) :
    20 ≤ b.length ∧ byteAt b 0 / 16 = 4 ∨ 40 ≤ b.length ∧ byteAt b 0 / 16 = 6 := by
  cases own with
  | icmp4 written => exact .inl ⟨(IpLayerOwedSource.encodes4_source written.encodes).1.1, by rw [written.first]⟩
  | igmp version long => exact .inl ⟨long, version⟩
  | icmp6 written =>
    have encodes := written.encodes ⟨fun _ => false, fun _ => true, fun _ => 0⟩
    exact .inr ⟨Witness.encodes6_len encodes, IpLayerOwedSource.encodes6_version encodes⟩
  | mld version long => exact .inr ⟨long, version⟩

/-- One in IPv4 is of ICMP or of IGMP. -/
theorem HostMessage.protocol4 {b : List UInt8} (own : HostMessage b) (four : byteAt b 0 / 16 = 4) :
    v4Protocol b = 1 ∨ v4Protocol b = 2 := by
  cases own with
  | icmp4 written icmp => exact .inl ((meaning4_kind written.encodes.2.2.2.2).1.symm.trans icmp)
  | igmp _ _ _ _ igmp => exact .inr igmp
  | icmp6 written =>
    have six := IpLayerOwedSource.encodes6_version (written.encodes ⟨fun _ => false, fun _ => true, fun _ => 0⟩)
    omega
  | mld version => omega

/-- A message that the host wrote is no later fragment. -/
theorem HostMessage.not_later {b : List UInt8} (own : HostMessage b) (hop : List UInt8) (tos : Nat) :
    laterFragment ⟨hop, b, tos⟩ = false := by
  unfold laterFragment
  cases own with
  | icmp4 written =>
    have version : byteAt b 0 / 16 = 4 := by rw [written.first]
    have first := (meaning4_reads written.encodes.2.2.2.2).2.2.2.2.1.symm.trans written.whole.1
    rw [frameKey4 version]
    simp [Whole.key4, first]
  | igmp version _ first =>
    rw [frameKey4 version]
    simp [Whole.key4, first]
  | icmp6 written =>
    have encodes := written.encodes ⟨fun _ => false, fun _ => true, fun _ => 0⟩
    rw [frameKey6 (Witness.encodes6_len encodes) (IpLayerOwedSource.encodes6_version encodes)]
    simp only [Whole.key6, ↓reduceIte, written.next]
    rfl
  | mld version long whole =>
    rw [frameKey6 long version]
    simp [Whole.key6, whole]

end IpLayerTop

namespace IpLayerQueue.OwedMessage

variable {m : OwedMessage}

/-- The next fragment is a later one when data of the message left before it. -/
theorem Fragmented.fragment_later (cut : m.Fragmented) : laterFragment m.fragment = decide (m.gone ≠ 0) := by
  have waiting := cut.waiting
  have most := cut.most
  have blocks := cut.gone8
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  rcases cut.datagram with ⟨four, -⟩ | ⟨six, -⟩
  · simp only [header, longest, four, ↓reduceIte] at waiting most
    have octets : m.fragment.bytes = fragment4 m.bytes m.gone (min m.left m.piece) := by simp [fragment, four]
    have place := fragment4_place m.bytes (length := min m.left m.piece) (show m.gone < 65536 by omega)
    have first := (fragment4_octets m.bytes m.gone (min m.left m.piece)).1
    rw [← octets] at place first
    simp only [laterFragment, frameKey4 (show byteAt m.fragment.bytes 0 / 16 = 4 by rw [first]), Whole.key4, place.offset_eq,
      Bool.false_eq_true, ↓reduceIte, bne_iff_ne]
    omega
  · simp only [header, longest, six, Nat.reduceEqDiff, ↓reduceIte] at waiting most
    have octets : m.fragment.bytes = fragment6 m.bytes m.identification m.gone (min m.left m.piece) := by simp [fragment, six]
    have fields := fragment6_fields m.bytes m.identification m.gone (min m.left m.piece)
    obtain ⟨-, next, word⟩ := fragment6_octets m.bytes m.identification m.gone (min m.left m.piece)
    rw [← octets] at fields next word
    simp only [laterFragment, frameKey6 fields.long fields.version, Whole.key6, ↓reduceIte, v6NextHeader, next, fragOffset, word,
      beq_self_eq_true, Bool.true_and, bne_iff_ne]
    split <;> omega

private theorem Fragmented.later_frames {m : OwedMessage} (cut : m.Fragmented) (some_ : m.piece ≠ 0) (begun : m.gone ≠ 0) :
    ∀ f ∈ m.frames, laterFragment f = true := by
  rw [frames_fragmented some_]
  refine List.forall_mem_cons.mpr ⟨by simpa [cut.fragment_later] using begun, ?_⟩
  split
  · nofun
  · rename_i more
    exact (cut.rest more).later_frames some_ (by simp only [OwedMessage.rest]; omega)
termination_by m.left
decreasing_by rw [rest_left]; omega

/-- Once a message has begun to leave, each frame that is left is a later fragment. -/
theorem Sound.later (sound : m.Sound) (begun : m.gone ≠ 0) : ∀ f ∈ m.frames, laterFragment f = true := by
  have way := sound.way
  split at way
  · exact absurd way.2 begun
  · exact way.later_frames ‹_› begun

/-- The frame that goes next is a later fragment when the message has begun to leave. -/
theorem Sound.first_later (sound : m.Sound) : laterFragment m.first = decide (m.gone ≠ 0) := by
  have way := sound.way
  unfold first
  split at way
  · simpa [‹m.piece = 0›, way.2] using sound.own.not_later m.nextHop m.tos
  · rw [ite_eq_right ‹_›]
    exact way.fragment_later

/-- The later fragments in front of a queue are those of the messages in front that have begun to leave. -/
theorem later_frames : ∀ {held : List OwedMessage}, (∀ m ∈ held, m.Sound) →
    (held.flatMap frames).takeWhile laterFragment = (held.takeWhile (·.gone ≠ 0)).flatMap frames ∧
    (held.flatMap frames).dropWhile laterFragment = (held.dropWhile (·.gone ≠ 0)).flatMap frames
  | [], _ => ⟨rfl, rfl⟩
  | m :: held, sound => by
    have ⟨first, rest⟩ := List.forall_mem_cons.mp sound
    by_cases begun : m.gone = 0
    · have stops : laterFragment m.first = false := by simp [first.first_later, begun]
      simp [begun, frames_cons, stops]
    · have ⟨front, back⟩ := later_frames rest
      simp only [List.flatMap_cons, List.takeWhile_append_of_pos (first.later begun), List.dropWhile_append_of_pos
          (first.later begun),
        front, back]
      simp [begun]

/-- The frame that goes next of a message that has not begun to leave stands behind them. -/
theorem first_fresh {held : List OwedMessage} (sound : ∀ n ∈ held, n.Sound) (there : m ∈ held) (start : m.gone = 0) :
    m.first ∈ (held.flatMap frames).dropWhile laterFragment := by
  rw [(later_frames sound).2]
  refine List.mem_flatMap.mpr ⟨m, ?_, by rw [frames_cons]; exact .head _⟩
  rw [← List.takeWhile_append_dropWhile (p := (·.gone ≠ 0)) (l := held)] at there
  exact (List.mem_append.mp there).resolve_left fun begun => by
    have := List.all_eq_true.mp (List.all_takeWhile (p := fun o : OwedMessage => decide (o.gone ≠ 0))) _ begun
    exact of_decide_eq_true this start

/-- The later fragments in front stay when a message is taken out that has not begun to leave. -/
theorem front_without {older newer : List OwedMessage} (sound : ∀ n ∈ older ++ m :: newer, n.Sound)
    (begun : ∀ n ∈ (older ++ m :: newer).tail, n.gone = 0) (start : m.gone = 0) :
    ((older ++ newer).flatMap frames).takeWhile laterFragment = ((older ++ m :: newer).flatMap frames).takeWhile laterFragment := by
  have fewer : (older ++ newer).Sublist (older ++ m :: newer) := (List.sublist_cons_self m newer).append_left older
  have none_ : newer.takeWhile (·.gone ≠ 0) = [] := by
    cases newer with
    | nil => rfl
    | cons n _ => exact List.takeWhile_cons_of_neg (by simp [begun n (by cases older <;> simp)])
  rw [(later_frames sound).1, (later_frames fun n there => sound n (fewer.subset there)).1]
  simp only [List.takeWhile_append, none_, List.takeWhile_cons_of_neg (p := fun n : OwedMessage => decide (n.gone ≠ 0)) (a := m)
      (by simp [start])]

/-- Behind them, exactly its frames are missing then. -/
theorem behind_split {older newer : List OwedMessage} (sound : ∀ n ∈ older ++ m :: newer, n.Sound)
    (begun : ∀ n ∈ (older ++ m :: newer).tail, n.gone = 0) (start : m.gone = 0) :
    ((older ++ m :: newer).flatMap frames).dropWhile laterFragment =
        (older.dropWhile (·.gone ≠ 0)).flatMap frames ++ (m.frames ++ newer.flatMap frames) ∧
      ((older ++ newer).flatMap frames).dropWhile laterFragment =
        (older.dropWhile (·.gone ≠ 0)).flatMap frames ++ newer.flatMap frames := by
  have fewer : (older ++ newer).Sublist (older ++ m :: newer) := (List.sublist_cons_self m newer).append_left older
  have fresh : newer.dropWhile (·.gone ≠ 0) = newer := by
    cases newer with
    | nil => rfl
    | cons n _ => exact List.dropWhile_cons_of_neg (by simp [begun n (by cases older <;> simp)])
  rw [(later_frames sound).2, (later_frames fun n there => sound n (fewer.subset there)).2]
  simp only [List.dropWhile_append, fresh, List.dropWhile_cons_of_neg (p := fun n : OwedMessage => decide (n.gone ≠ 0)) (a := m)
      (by simp [start])]
  split
  · rename_i none_
    rw [List.isEmpty_iff.mp none_]
    simp
  · simp

/-- Behind the later fragments in front stands nothing new once a message is taken out that has not begun to leave. -/
theorem behind_without {older newer : List OwedMessage} (sound : ∀ n ∈ older ++ m :: newer, n.Sound) (start : m.gone = 0) :
    ((older ++ newer).flatMap frames).dropWhile laterFragment ⊆
      ((older ++ m :: newer).flatMap frames).dropWhile laterFragment := by
  have fewer : (older ++ newer).Sublist (older ++ m :: newer) := (List.sublist_cons_self m newer).append_left older
  rw [(later_frames sound).2, (later_frames fun n there => sound n (fewer.subset there)).2]
  have less : ((older ++ newer).dropWhile (·.gone ≠ 0)).Sublist ((older ++ m :: newer).dropWhile (·.gone ≠ 0)) := by
    simp only [List.dropWhile_append]
    split
    · rw [List.dropWhile_cons_of_neg (by simp [start])]
      exact (List.dropWhile_sublist _).cons _
    · exact (List.sublist_cons_self m newer).append_left _
  intro f there
  obtain ⟨n, held, inside⟩ := List.mem_flatMap.mp there
  exact List.mem_flatMap.mpr ⟨n, less.subset held, inside⟩

/-- Without the rest of the message in front, what stays behind a frame that goes are the frames of the other messages. -/
theorem drop_rest {held : List OwedMessage} (sound : ∀ o ∈ m :: held, o.Sound) (begun : ∀ o ∈ held, o.gone = 0) :
    (m.after.flatMap frames ++ held.flatMap frames).dropWhile laterFragment = held.flatMap frames := by
  rw [List.dropWhile_append_of_pos]
  · cases held with
    | nil => rfl
    | cons n held =>
      have starts : laterFragment n.first = false := by simp [(sound n (by simp)).first_later, begun n (by simp)]
      simp [frames_cons, starts]
  · intro f there
    obtain ⟨o, inside, there⟩ := List.mem_flatMap.mp there
    refine ((sound m (by simp)).after o inside).later ?_ f there
    unfold after at inside
    split at inside
    · cases inside
    · obtain rfl := List.mem_singleton.mp inside
      simp only [OwedMessage.rest]
      omega

/-- Behind the messages in front that have begun to leave stands none that has, when only the first message may. -/
theorem behind_begun {held : List OwedMessage} (begun : ∀ m ∈ held.tail, m.gone = 0) :
    ∀ m ∈ held.dropWhile (·.gone ≠ 0), m.gone = 0 := by
  cases held with
  | nil => nofun
  | cons m held =>
    by_cases none_ : m.gone = 0
    · simpa [none_] using begun
    · intro n inside
      rw [List.dropWhile_cons_of_pos (by simp [none_])] at inside
      exact begun n ((List.dropWhile_sublist _).subset inside)

/-- The frames owed go the ways chosen for them when the messages do, where only the first message may have begun to leave. -/
theorem rehop_owed {pick : Bool → StackBoundary.Frame → Option (List UInt8)} (way : ∀ begun, OneWay (pick begun))
    {held : List OwedMessage} (sound : ∀ m ∈ held, m.Sound) (begun : ∀ m ∈ held.tail, m.gone = 0) :
    recheckAll (fun begun f => (pick begun f).map ({ f with nextHop := · })) (held.flatMap frames) =
      (held.filterMap fun m => m.rehop (pick (m.gone ≠ 0))).flatMap frames := by
  obtain ⟨front, back⟩ := later_frames sound
  unfold recheckAll
  rw [front, back, (way true).owed fun m inside => sound m ((List.takeWhile_sublist _).subset inside),
    (way false).owed fun m inside => sound m ((List.dropWhile_sublist _).subset inside), ← List.flatMap_append]
  conv_rhs => rw [← List.takeWhile_append_dropWhile (p := (·.gone ≠ 0)) (l := held), List.filterMap_append]
  congr 2
  · exact List.filterMap_congr fun m inside => by rw [List.all_eq_true.mp List.all_takeWhile _ inside]
  · exact List.filterMap_congr fun m inside => by simp [behind_begun begun m inside]

/-- Behind the rest of a begun datagram, what is left of the frames owed starts with no later fragment. -/
theorem rehop_starts {pick : StackBoundary.Frame → Option (List UInt8)} (way : OneWay pick) {held : List OwedMessage}
    (all : ∀ m ∈ held, m.Sound) (begun : ∀ m ∈ held.tail, m.gone = 0) :
    (((held.flatMap frames).dropWhile laterFragment).filterMap fun f => (pick f).map ({ f with nextHop := · })).takeWhile
      laterFragment = [] := by
  have sound : ∀ m ∈ held.dropWhile (·.gone ≠ 0), m.Sound := fun m inside => all m ((List.dropWhile_sublist _).subset inside)
  rw [(later_frames all).2, way.owed sound, (later_frames fun m inside => ?_).1]
  · suffices (List.filterMap (rehop pick) (held.dropWhile (·.gone ≠ 0))).takeWhile (·.gone ≠ 0) = [] by rw [this]; rfl
    cases left : List.filterMap (rehop pick) (held.dropWhile (·.gone ≠ 0)) with
    | nil => rfl
    | cons n rest =>
      obtain ⟨m, there, made⟩ := List.mem_filterMap.mp (left ▸ List.mem_cons_self : n ∈ List.filterMap (rehop pick) _)
      obtain ⟨hop, -, rfl⟩ := Option.map_eq_some_iff.mp made
      simp [behind_begun begun m there]
  · obtain ⟨m, there, made⟩ := List.mem_filterMap.mp inside
    exact way.sound (sound _ there) made

end IpLayerQueue.OwedMessage
