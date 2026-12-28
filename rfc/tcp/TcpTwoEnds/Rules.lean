import TcpProtoSpec.SendStream

/-! # Two ends of one connection: what the proof reads of each end's log

`EndOk` names the rules of `rfc/tcp` that say which octets a segment has, which octets a RECEIVE gives, and where the end of the
stream is. Offsets are natural numbers, counted from the octet after the SYN. -/

set_option autoImplicit false

namespace TcpProtoSpec.TwoEnds

open TcpProtoSpec.SendStream

variable {M : Type} {net : Network} {cfg : LocalConfig} {a : Agreed} {tr more : List (Entry M)}

/-- The rules of one connection log that the two ends need; each is a part of `EndpointTrace`. -/
structure EndOk (net : Network) (cfg : LocalConfig) (a : Agreed) (tr : List (Entry M)) : Prop where
  shape : ShapeOk tr
  events : ∀ pe ∈ withPrefix (proj tr), EventOk net cfg a pe
  sends : SendDataOk a tr
  closed : SendAfterCloseOk tr
  fin : FinAfterCloseOk a tr
  receives : ReceiveDataOk a tr

theorem EndOk.prefix (ok : EndOk net cfg a (tr ++ more)) : EndOk net cfg a tr where
  shape e there := ok.shape e (List.mem_append_left _ there)
  events pe there := ok.events pe (by rw [proj_append]; exact withPrefix_append_mem there)
  sends pe there := ok.sends pe (prefixes_append _ _ there)
  closed pe there := ok.closed pe (prefixes_append _ _ there)
  fin pe there := ok.fin pe (prefixes_append _ _ there)
  receives pe there := ok.receives pe (prefixes_append _ _ there)

/-- The octets of the peer that RCV.NXT has passed. -/
abbrev passed (a : Agreed) (tr : List (Entry M)) : Nat := (peerOctets a (proj tr)).length

/-- How far SND.NXT may be ahead of SND.UNA (`HasIss.span`): the largest window. -/
abbrev flight : Nat := 65535 * 2 ^ 14

/-- The most octets of one end that may have been on the wire since a segment that is taken was sent. -/
abbrev mostOnWire : Nat := 2 ^ 30

/-- Two offsets with one sequence number, less than a whole sequence space apart, are one. -/
theorem same_of_near {s : UInt32} {m n : Nat} (same : s + UInt32.ofNat m = s + UInt32.ofNat n) (below : m < n + 2 ^ 32)
    (above : n < m + 2 ^ 32) : m = n := by
  have same := congrArg UInt32.toNat ((UInt32.add_right_inj s).mp same)
  rw [UInt32.toNat_ofNat', UInt32.toNat_ofNat'] at same
  omega

theorem sentNew_mono (a : Agreed) (before after : List (Entry M)) : sentNew a before ≤ sentNew a (before ++ after) := by
  induction after using List.reverseRecOn with
  | nil => rw [List.append_nil]
  | append_singleton after e ih => rw [← List.append_assoc, sentNew_snoc]; exact Nat.le_add_right_of_le ih

/-- With `ShapeOk`, a segment that came is entered with its values. -/
theorem received_of_event {e : Entry M} {r : Rx}
    (shape : match e with | .wire (.sent _) | .wire (.received _) => False | _ => True) (has : e.event? = some (.received r)) :
    ∃ m, e = .received r m := by
  cases e with
  | wire e => cases e <;> simp_all [Entry.event?]
  | user _ call => cases call <;> simp [Entry.event?] at has
  | _ => simp_all [Entry.event?]

/-- A segment that came has its entry in the log. -/
theorem EndOk.came_at {r : Rx} (ok : EndOk net cfg a tr) (there : r ∈ rxs (proj tr)) :
    ∃ before m after, tr = before ++ .received r m :: after := by
  obtain ⟨event, inProj, is⟩ := List.mem_filterMap.mp there
  obtain ⟨e, inLog, has⟩ := List.mem_filterMap.mp inProj
  obtain rfl : event = .received r := by cases event <;> simp_all [Event.rx?]
  obtain ⟨m, rfl⟩ := received_of_event (ok.shape e inLog) has
  obtain ⟨before, after, split⟩ := List.append_of_mem inLog
  exact ⟨before, m, after, split⟩

end TcpProtoSpec.TwoEnds
