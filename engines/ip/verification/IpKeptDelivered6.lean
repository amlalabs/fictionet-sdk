import IpDelivered
import IpKeptSlots
import IpPacketPrefix

/-!
# Every held IPv6 delivery is its whole packet

The fact `Kept.delivered6` (`IpGood.lean`) states of the spec machine: every
IPv6 delivery it holds quotes exactly the packet it came from, so the Payload
Length (or the Jumbo Payload Length) of the quoted octets is the rest of them
(RFC 8200 3, RFC 2675 2).

Only `Dispatch6.upper` adds an IPv6 delivery, with `invoking := p.take limit`.
At the top `limit` is `40 + payloadLength6 p`. Cutting the packet there keeps
its Payload Length, and when that is zero, its Jumbo Payload option: the walk
reaches an upper header or a Fragment header only after the whole first
Hop-by-Hop header lies within `limit` (`walk_first_hopByHop`). A reassembled
packet is rebuilt with its Payload Length set from its own length (RFC 8200
4.5), and its stored header holds the 40-octet IPv6 header (`Kept.zeroStored`).
-/

namespace IpSpec

open FictionetSpec.Ip (byteAt v6NextHeader v6PayloadLength v6JumboField v6PacketPayloadLength)
open Interface (be16_eq payloadLength_take_prefix)

/-- What `Kept.delivered6` says of one delivery. -/
def Whole6 (d : Delivery) : Prop :=
  d.ipv6 = true → 40 + payloadLength6 d.invoking = d.invoking.length

/-- What `Kept.delivered6` says of a machine. -/
def DeliveredWhole6 (s : Machine) : Prop := ∀ d ∈ s.delivered, Whole6 d

/-- The first `limit` octets of `p` are a whole IPv6 packet. -/
def Whole6At (p : List UInt8) (limit : Nat) : Prop :=
  40 + payloadLength6 (p.take limit) = (p.take limit).length

/-- The walk results after which a packet goes on: an upper header or a
Fragment header. -/
def Reached : Walk → Prop
  | .upper .. => True
  | .fragment .. => True
  | _ => False

/-- From the first header after the IPv6 header, a Hop-by-Hop header lets the
walk go on only when all of it lies within the packet (RFC 8200 4.3; RFC 2675
3 when the Payload Length is zero). -/
theorem walk_first_hopByHop (cfg : Config) (p : List UInt8) (limit : Nat) (mc : Bool)
    (fuel position field : Nat) (reached : Reached (walk cfg p limit mc fuel 0 position field true)) :
    position + (8 + 8 * byteAt p (position + 1)) ≤ limit := by
  cases fuel with
  | zero => simp [walk, Reached] at reached
  | succ fuel =>
    simp only [walk] at reached
    repeat' split at reached
    all_goals first
      | (simp only [Reached] at reached; done)
      | simp_all

/-- A walk that goes on from the top of a packet `p` of `40 + payloadLength6 p`
octets (`first`), or from inside a whole packet, leaves the first `limit`
octets a whole packet. -/
theorem whole_of_walk {cfg : Config} {p : List UInt8} {limit nh position field : Nat}
    {first : Bool} (reached : Reached (walkFrom cfg p limit nh position field first))
    (lim : limit ≤ p.length)
    (top : first = true → nh = byteAt p 6 ∧ position = 40 ∧ 40 + payloadLength6 p = limit)
    (inner : first = false → Whole6At p limit) : Whole6At p limit := by
  cases first with
  | false => exact inner rfl
  | true =>
    obtain ⟨named, start, length⟩ := top rfl
    have header : v6NextHeader p ≠ 0 ∨ 48 + 8 * byteAt p 41 ≤ limit := by
      by_cases zero : v6NextHeader p = 0
      · right
        have nh0 : nh = 0 := by rw [named]; exact zero
        subst nh0 start
        have hb : 40 + (8 + 8 * byteAt p 41) ≤ limit :=
          walk_first_hopByHop cfg p limit _ _ 40 _ reached
        omega
      · exact .inl zero
    unfold Whole6At
    rw [payloadLength_take_prefix p limit (by omega) header, List.length_take]
    omega

/-- A reassembled IPv6 packet is whole: its Payload Length is set from its
length (RFC 8200 4.5), and when that is zero it is 40 octets, too short for a
Hop-by-Hop header. -/
theorem rebuild_whole6 (z : Zero) (out : List UInt8) (code : Nat)
    (long : 40 ≤ z.header.length) (small : z.header.length - 40 + out.length ≤ 65535) :
    40 + payloadLength6 (rebuildEcn6 z out code) = (rebuildEcn6 z out code).length := by
  have length := Reassembly6.rebuildEcn6_length z out code
  have base : v6PayloadLength (rebuildEcn6 z out code) = z.header.length - 40 + out.length := by
    rw [Reassembly6.rebuild_split z out code long]
    simp only [v6PayloadLength, be16_eq]
    rw [Reassembly6.byteAt_append _ _ 4 (by simp only [List.length_set]; omega),
      Reassembly6.byteAt_append _ _ 5 (by simp only [List.length_set]; omega),
      Reassembly6.byteAt_set_ne _ 1 4 _ (by omega),
      Reassembly6.byteAt_set_ne _ 1 5 _ (by omega),
      Reassembly6.byteAt_set_ne _ 5 4 _ (by omega),
      Reassembly6.byteAt_set_self _ 4 _ (by omega),
      Reassembly6.byteAt_set_self _ 5 _ (by simp only [List.length_set]; omega)]
    simp only [UInt8.toNat_ofNat']
    omega
  unfold payloadLength6 v6PacketPayloadLength
  by_cases empty : v6PayloadLength (rebuildEcn6 z out code) = 0
  · have missing : v6JumboField (rebuildEcn6 z out code) = none := by
      unfold v6JumboField
      rw [ite_eq_right (by rw [length]; omega)]
    rw [ite_eq_left empty, missing]
    simp only [Option.map_none, Option.getD_none]
    omega
  · rw [ite_eq_right empty, base]
    omega

theorem dispatch6_whole {cfg p limit protocol position fragmented linkGroup} {s s' : Machine}
    (d : Dispatch6 cfg p limit protocol position fragmented linkGroup s s')
    (whole : Whole6At p limit) (held : DeliveredWhole6 s) : DeliveredWhole6 s' := by
  cases d with
  | upper =>
    intro x mem
    simp only [deliver_delivered, List.mem_append, List.mem_singleton] at mem
    rcases mem with old | rfl
    · exact held x old
    · intro _
      exact whole
  | _ =>
    intro x mem
    exact held x mem

theorem dispatch4_whole {cfg h payload fragmented reportable invoking} {s s' : Machine}
    (d : Dispatch4 cfg h payload fragmented reportable invoking s s')
    (held : DeliveredWhole6 s) : DeliveredWhole6 s' := by
  cases d with
  | upper =>
    intro x mem
    simp only [deliver_delivered, List.mem_append, List.mem_singleton] at mem
    rcases mem with old | rfl
    · exact held x old
    · intro v6
      simp [delivery4] at v6
  | _ =>
    intro x mem
    first
      | exact held x mem
      | exact held x (by simpa using mem)

theorem receive4_whole {cfg : Config} {s s' : Machine} {p : List UInt8} {b : LinkCast}
    (h : Receive4 cfg s p b s') (held : DeliveredWhole6 s) : DeliveredWhole6 s' := by
  cases h with
  | whole s1 _ _ _ _ _ _ _ flush dispatch =>
    rcases flush with e | ⟨_, e⟩ <;> subst e
    · exact dispatch4_whole dispatch held
    · exact dispatch4_whole dispatch (fun x mem => held x (by simpa using mem))
  | finish =>
    rename_i dispatch
    exact dispatch4_whole dispatch (fun x mem => held x (by simpa using mem))
  | _ =>
    intro x mem
    first
      | exact held x mem
      | exact held x (by simpa using mem)

theorem receive6_whole {cfg : Config} {s s' : Machine} {p : List UInt8}
    {limit nh position field : Nat} {first lm fragmented : Bool}
    (h : Receive6 cfg s p limit nh position field first lm fragmented s')
    (ok : SlotsOk s) (pos : 40 ≤ position) (fld : field < position) (lim : limit ≤ p.length)
    (six : 6 ≤ field)
    (top : first = true → nh = byteAt p 6 ∧ position = 40 ∧ 40 + payloadLength6 p = limit)
    (inner : first = false → Whole6At p limit)
    (held : DeliveredWhole6 s) : DeliveredWhole6 s' := by
  induction h with
  | upper s s' p limit nh position field first lm fragmented protocol fp walked dispatch =>
    have reached : Reached (walkFrom cfg p limit nh position field first) := by
      rw [walked]; trivial
    exact dispatch6_whole dispatch (whole_of_walk reached lim top inner) held
  | atomic s s' p limit nh position field first lm fragmented fp f walked whole rest ih =>
    have reached : Reached (walkFrom cfg p limit nh position field first) := by
      rw [walked]; trivial
    obtain ⟨after, before, inside⟩ :=
      Reassembly6.walk_fragment cfg p limit _ _ _ _ _ _ fld walked
    exact ih ok (by omega) (by omega) lim (by omega) (fun h => by cases h)
      (fun _ => whole_of_walk reached lim top inner) held
  | finish s s' p limit nh position field first lm fragmented fp f n z out code walked queueable
      fits room clean done sized reassembled ecn chosen rest ih =>
    obtain ⟨after, before, inside⟩ :=
      Reassembly6.walk_fragment cfg p limit _ _ _ _ _ _ fld walked
    have slot := zeroOk_accumulate ok (key6 p fp) (piece6 p limit fp)
      (zeroIf6 cfg p limit fp f lm (piece6 p limit fp))
      (zeroIf6_ok cfg lm (piece6 p limit fp) (by omega) before inside lim
          (queueable_zero_small queueable)
          (Reassembly6.walk_fragment_six cfg p limit _ _ _ _ _ _ six (by omega) walked))
    obtain ⟨start, named, _, _, _, _, six'⟩ := slot z done.2.2
    change 40 ≤ z.header.length at start
    have length : (rebuildEcn6 z out code).length = z.header.length + n := by
      rw [Reassembly6.rebuildEcn6_length, reassembled.1]
    refine ih (slotsOk_put_none _ ok) start named (Nat.le_of_eq length.symm) (six' _ _ _ rfl)
      (fun h => by cases h) ?_
      (fun x mem => held x (by simpa using mem))
    intro _
    unfold Whole6At
    rw [List.take_of_length_le (Nat.le_of_eq length)]
    exact rebuild_whole6 z out code start (by rw [reassembled.1]; exact sized.1)
  | _ =>
    intro x mem
    first
      | exact held x mem
      | exact held x (by simpa using mem)

theorem transition_whole {cfg : Config} {s s' : Machine} {m : Message}
    (h : Transition cfg s m s') (ok : SlotsOk s) (held : DeliveredWhole6 s) :
    DeliveredWhole6 s' := by
  cases h with
  | packet4 =>
    rename_i receive handled
    intro x mem
    rw [icmpDrain_delivered handled] at mem
    exact receive4_whole receive held x mem
  | packet6 =>
    rename_i wf addressed receive handled
    intro x mem
    rw [icmpDrain_delivered handled] at mem
    exact receive6_whole receive ok (Nat.le_refl 40) (by omega) wf.2.2 (by omega)
      (fun _ => ⟨rfl, rfl, rfl⟩) (fun h => by cases h) held x mem
  | tick =>
    rename_i later handled
    intro x mem
    rw [icmpDrain_delivered handled] at mem
    exact held x mem
  | portUnreachable4 | portUnreachable6 =>
    rename_i handled
    intro x mem
    rw [icmpDrain_delivered handled] at mem
    simp only [report_delivered, Machine.forgetDelivery] at mem
    exact held x (List.mem_of_mem_eraseIdx mem)
  | releaseDelivery =>
    intro x mem
    simp only [Machine.forgetDelivery] at mem
    exact held x (List.mem_of_mem_eraseIdx mem)
  | _ =>
    intro x mem
    exact held x mem

theorem admitted_whole {cfg : Config} {s s' : Machine} {m : Message}
    (h : Admitted cfg s m s') (ok : SlotsOk s) (held : DeliveredWhole6 s) :
    DeliveredWhole6 s' := by
  cases h with
  | accept action => exact transition_whole action ok held
  | congested => exact fun x mem => held x mem

end IpSpec

#print axioms IpSpec.walk_first_hopByHop
#print axioms IpSpec.rebuild_whole6
#print axioms IpSpec.receive6_whole
#print axioms IpSpec.admitted_whole
