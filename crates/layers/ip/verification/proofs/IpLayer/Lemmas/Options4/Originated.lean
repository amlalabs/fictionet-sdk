import Ipv4Encode.OptionsAndWalk
import RfcFormIpHost
import IpLayer.Lemmas.Options4.Frame

/-! # The options that a host sends, from those it is given

`AreaOk` is what the encoder asks of an area of IPv4 options. `Originated` says how the area that this host sends comes
from the one it is given: as it stands, but for the one Timestamp option in which nothing is recorded yet, which takes
its step (RFC 1122 3.2.1.8 (e)). -/

open FictionetSpec.Ip FictionetSpec.Ip.Host Ipv4Options

set_option autoImplicit false

namespace IpLayerOptions

/-- An area of options that a sender may write into a header. -/
structure AreaOk (area : Bytes) : Prop where
  framed : (frameIpv4Options 20 area).error = none
  padding : ∀ o ∈ (frameIpv4Options 20 area).padding, o = 0
  walk : walkOk true false 0 (frameIpv4Options 20 area).items = true

/-- A Timestamp option that holds `data`, with nothing recorded, holds `data'` after the step of its host `me`. -/
structure Stamped (me : BitVec 32) (data data' : Bytes) : Prop where
  long : data'.length = data.length
  flag : byteAt data' 1 % 16 = byteAt data 1 % 16
  step : ∃ ts : BitVec 32, 2 ^ 31 ≤ ts.toNat ∧
    TimestampStep 5 (BitVec.ofNat 4 (byteAt data 1 / 16)) (byteAt data 1 % 16) (data.drop 2) me ts
      (byteAt data' 0) (BitVec.ofNat 4 (byteAt data' 1 / 16)) (data'.drop 2)

/-- The area `area'` that the host `me` sends when it is given `area`. -/
inductive Originated (me : BitVec 32) (area : Bytes) : Bytes → Prop
  | same (none : ∀ p len data, (p, .tlv 68 len data) ∈ (frameIpv4Options 20 area).items → byteAt data 0 ≠ 5) :
      Originated me area area
  | stamped {before after : List (Nat × RawOption)} {p len : Nat} {data data' area' : Bytes}
      (items : (frameIpv4Options 20 area).items = before ++ (p, .tlv 68 len data) :: after)
      (first : byteAt data 0 = 5) (step : Stamped me data data')
      (frames : frameIpv4Options 20 area' =
        { frameIpv4Options 20 area with items := before ++ (p, .tlv 68 len data') :: after }) :
      Originated me area area'

/-- No host and no time gives a step for a Timestamp option in `area` in which nothing is recorded yet: "the overflow
count itself overflows", or there is "not enough room for a full timestamp" (RFC 791 3.1). -/
def NoRoom (area : Bytes) : Prop :=
  ∃ p len data, (p, .tlv 68 len data) ∈ (frameIpv4Options 20 area).items ∧ byteAt data 0 = 5 ∧
    ∀ me ts pointer overflow after, ¬ TimestampStep 5 (BitVec.ofNat 4 (byteAt data 1 / 16)) (byteAt data 1 % 16)
      (data.drop 2) me ts pointer overflow after

theorem decode68 (len : Nat) (data : Bytes) : decodeIpv4Option (.tlv 68 len data) =
    .timestamp (byteAt data 0) (BitVec.ofNat 4 (byteAt data 1 / 16)) (byteAt data 1 % 16) (data.drop 2) := by
  simp [decodeIpv4Option]

private theorem bit68 (len : Nat) (data : Bytes) : bitOf (.tlv 68 len data) = 32 := by simp [bitOf, bitNum]

/-- An option decodes to a Timestamp option with pointer 5 only if it is one. -/
private theorem of_decode {r : RawOption} {overflow : BitVec 4} {flag : Nat} {area : Bytes}
    (is : decodeIpv4Option r = .timestamp 5 overflow flag area) : ∃ len data, r = .tlv 68 len data ∧ byteAt data 0 = 5 := by
  unfold decodeIpv4Option at is
  split at is
  · cases is
  · cases is
  · split_ifs at is with h1 h2 h3 h4
    subst h4
    exact ⟨_, _, rfl, (Ipv4Option.timestamp.inj is).1⟩

/-- Every option is fit to be sent. -/
theorem AreaOk.option {area : Bytes} (ok : AreaOk area) :
    ∀ x ∈ (frameIpv4Options 20 area).items, ipv4OptionErrors x.1 x.2 true = [] := by
  have : ∀ (items : List (Nat × RawOption)) seen, walkOk true false seen items = true →
      ∀ x ∈ items, ipv4OptionErrors x.1 x.2 true = [] := by
    intro items
    induction items with
    | nil => simp
    | cons first items ih =>
      intro seen walk
      simp only [walkOk] at walk
      split_ifs at walk with _ good
      rintro x (_ | ⟨_, more⟩)
      · simp [optErr] at good; exact good.1
      · exact ih _ walk x more
  exact this _ _ ok.walk

/-- The options of an area, as IP reads those of a request. -/
theorem AreaOk.request {area : Bytes} (ok : AreaOk area) :
    requestOptions4 area = some ((frameIpv4Options 20 area).items.map (decodeIpv4Option ·.2)) := by
  simp only [requestOptions4, ok.framed, Ipv4Encode.interpret_ok _ true (fun p r m => ok.option (p, r) m),
    ite_eq_left ok.padding, List.map_map]
  rfl

theorem NoRoom.time {area : Bytes} (full : NoRoom area) (ok : AreaOk area) : Whole.TimeWithoutRoom area := by
  obtain ⟨p, len, data, mem, first, none⟩ := full
  exact ⟨_, _, _, _, ok.request, List.mem_map.mpr ⟨_, mem, by rw [decode68, first]⟩, none⟩

/-- There is one Timestamp option at most. -/
private theorem others {before after : List (Nat × RawOption)} {x : Nat × RawOption} {seen : Nat} (bit : bitOf x.2 = 32)
    (walk : walkOk true false seen (before ++ x :: after) = true) : ∀ y ∈ before ++ after, bitOf y.2 ≠ 32 := by
  induction before generalizing seen with
  | nil =>
    simp only [List.nil_append, walkOk] at walk
    split_ifs at walk
    exact no_more_timestamps (by simp [bit]; exact .inr (by decide)) walk
  | cons first before ih =>
    simp only [List.cons_append, walkOk] at walk
    split_ifs at walk
    rintro y (_ | ⟨_, more⟩)
    · intro one
      exact no_more_timestamps (by simp [one]; exact .inr (by decide)) walk x (by simp) bit
    · exact ih walk y more

/-- A Timestamp option that a sender may write has its pointer and its flags. -/
theorem timestamp_size {p len : Nat} {data : Bytes} (good : optErr true p (.tlv 68 len data) = false) : 4 ≤ len := by
  by_contra less
  simp [optErr, ipv4OptionErrors, show len < 4 by omega] at good

/-- Options that a host sends have room for its step. -/
theorem Originated.room {me : BitVec 32} {area area' : Bytes} (sent : Originated me area area') (ok : AreaOk area) :
    ¬ NoRoom area := by
  rintro ⟨p, len, data, mem, first, full⟩
  cases sent with
  | same none => exact none p len data mem first
  | stamped items _ step _ =>
    obtain ⟨-, -, ts, -, step⟩ := step
    rw [items, List.mem_append, List.mem_cons] at mem
    have others := others (bit68 _ _) (items ▸ ok.walk) (p, .tlv 68 len data)
    rcases mem with mem | is | mem
    · exact others (List.mem_append_left _ mem) (bit68 _ _)
    · cases is; exact full _ _ _ _ _ step
    · exact others (List.mem_append_right _ mem) (bit68 _ _)

/-- The stamped option is fit to be sent. -/
private theorem Stamped.good {me : BitVec 32} {data data' : Bytes} {p len : Nat} (step : Stamped me data data')
    (size : data.length + 2 = len) (good : optErr true p (.tlv 68 len data) = false) :
    optErr true p (.tlv 68 len data') = false := by
  obtain ⟨long, flag, ts, -, le, -, -, kind, step⟩ := step
  have four := timestamp_size good
  have next : ¬ byteAt data' 0 < 5 ∧ (byteAt data' 0 - 5) % (if byteAt data 1 % 16 = 0 then 4 else 8) = 0 := by
    split_ifs at step ⊢ <;> omega
  simp [optErr, ipv4OptionErrors, SecBadOpt, flag, kind, next, show ¬ len < 4 by omega]

/-- What a host sends for options that a sender may write is such options, and those that RFC 1122 3.2.1.8 (e) asks
for. The time is no standard value, so no clock is asked. -/
theorem Originated.ok {me : BitVec 32} {area area' : Bytes} (sent : Originated me area area') (ok : AreaOk area) :
    AreaOk area' ∧ ∀ clockMs, Ipv4OriginatedOptions me clockMs none
      ((frameIpv4Options 20 area).items.map (decodeIpv4Option ·.2))
      ((frameIpv4Options 20 area').items.map (decodeIpv4Option ·.2)) := by
  have unlike {r : RawOption} (not : ∀ len data, r = .tlv 68 len data → byteAt data 0 ≠ 5) :
      match decodeIpv4Option r with
      | .timestamp 5 _ _ _ => TimestampStamped me none (decodeIpv4Option r) (decodeIpv4Option r)
      | _ => decodeIpv4Option r = decodeIpv4Option r := by
    split
    · rename_i is
      obtain ⟨len, data, is, five⟩ := of_decode is
      exact absurd five (not _ _ is)
    · rfl
  cases sent with
  | same none =>
    refine ⟨ok, fun clockMs => ⟨by simp [StandardTime], rfl, fun i op op' at1 at2 => ?_⟩⟩
    obtain rfl := Option.some.inj (at1.symm.trans at2)
    obtain ⟨x, mem, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? at1)
    exact unlike fun len data is => none x.1 len data (is ▸ mem)
  | @stamped before after p len data data' _ items first step frames =>
    have walk := items ▸ ok.walk
    have others := others (bit68 len data) walk
    have size : data.length + 2 = len := by
      obtain ⟨_, _, _, _, _, _, _, _, size, _⟩ := frame_split before 20 area items
      exact size
    have good : optErr true p (.tlv 68 len data) = false := by
      have := ok.option (p, .tlv 68 len data) (by simp [items])
      simpa [optErr, SecBadOpt] using this
    refine ⟨⟨by rw [frames]; exact ok.framed, by rw [frames]; exact ok.padding, ?_⟩, fun clockMs =>
      ⟨by simp [StandardTime], by simp [items, frames], fun i op op' at1 at2 => ?_⟩⟩
    · rw [frames]
      exact walk_with (by simp [bit68]) (step.good size good) before 0 walk
    · rw [items] at at1
      rw [frames] at at2
      simp only [List.map_append, List.map_cons, List.getElem?_append, List.getElem?_cons, List.length_map] at at1 at2
      have other {l : List (Nat × RawOption)} {j : Nat} (sub : ∀ y ∈ l, y ∈ before ++ after)
          (at1 : (l.map (decodeIpv4Option ·.2))[j]? = some op) (at2 : (l.map (decodeIpv4Option ·.2))[j]? = some op') :
          match op with
          | .timestamp 5 _ _ _ => TimestampStamped me none op op'
          | _ => op' = op := by
        obtain rfl := Option.some.inj (at1.symm.trans at2)
        obtain ⟨x, mem, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? at1)
        exact unlike fun len data is => absurd (is ▸ bit68 len data) (others x (sub x mem))
      split at at1
      · rename_i lt
        rw [ite_eq_left lt] at at2
        exact other (by simp +contextual) at1 at2
      · rename_i ge
        rw [ite_eq_right ge] at at2
        split at at1
        · rename_i zero
          rw [ite_eq_left zero] at at2
          obtain rfl := Option.some.inj at1
          obtain rfl := Option.some.inj at2
          obtain ⟨-, flag, ts, late, step⟩ := step
          simp only [decode68, first]
          exact ⟨_, _, _, ts, by rw [flag], late, step⟩
        · rename_i zero
          rw [ite_eq_right zero] at at2
          exact other (by simp +contextual) at1 at2

/-- Zeros are the End of Option List and its padding. -/
private theorem frame_zeros (n : Nat) : (frameIpv4Options 20 (List.replicate n 0)).error = none ∧
    (∀ o ∈ (frameIpv4Options 20 (List.replicate n 0)).padding, o = 0) ∧
    ((frameIpv4Options 20 (List.replicate n 0)).items = [] ∨
      (frameIpv4Options 20 (List.replicate n 0)).items = [(20, .single 0)]) := by
  cases n with
  | zero => rw [List.replicate_zero, frameIpv4Options]; simp
  | succ n => rw [List.replicate_succ, frame0 _ _ _ rfl]; simp

theorem AreaOk.zeros (n : Nat) : AreaOk (List.replicate n 0) := by
  obtain ⟨framed, padding, items⟩ := frame_zeros n
  refine ⟨framed, padding, ?_⟩
  rcases items with items | items <;> rw [items] <;> rfl

theorem Originated.zeros (me : BitVec 32) (n : Nat) : Originated me (List.replicate n 0) (List.replicate n 0) := by
  refine .same ?_
  rcases (frame_zeros n).2.2 with items | items <;> simp [items]

end IpLayerOptions
