import FictionetEngineLink
import LinkHostRules
import CodecMeaning.Equality

/-! # The frames the Rust takes are the ones IEEE 802.3 says the station takes

`Link::receive` (`engines/link/src/ipv4.rs`) first asks `addressed` whether a
frame is for the station, and drops it when not. `rfc/link` states which
frames are a station's as IEEE 802.3's address recognition
(`Link.Eth.Recognition`, clause 4.2.4.1.1): its individual address, the
broadcast address, and the group addresses higher layers activated; with
promiscuous receive mode off, no other. `addressed_refines` proves that the
translated `addressed` answers exactly that, for every destination, at the
station whose individual address is the link's own and whose active group
addresses are the group addresses the link takes (`recognition`): the
all-nodes group, the solicited-node groups of its addresses, and the groups
IP joined. IEEE 802.3 leaves which group addresses are active to the higher
layers.

On the way: the Rust takes every frame to its own address
(`addressed_station`) and to broadcast (`addressed_broadcast`), and drops
every frame to another individual address (`addressed_individual`).

The Rust's six address octets are read as `rfc/link`'s `Link.Eth.Mac`,
octet for octet, in the order sent (`mac`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_link

namespace LinkRecognition

/-- The Rust's six address octets as `rfc/link`'s address, in the same
order. -/
def mac (a : Std.Array U8 6#usize) : Link.Eth.Mac :=
  Vector.ofFn fun i => Link.ofWire (a.val.getD i.val 0#u8)

theorem ofWire_toNat (x : U8) : (Link.ofWire x).toNat = x.val := rfl

theorem ofWire_injective {x y : U8} (h : Link.ofWire x = Link.ofWire y) : x = y := by
  apply UScalar.eq_of_val_eq
  rw [← ofWire_toNat x, ← ofWire_toNat y, h]

/-- Two Rust addresses read the same only when they are the same. -/
theorem mac_injective {a b : Std.Array U8 6#usize} (h : mac a = mac b) : a = b := by
  apply Aeneas.Std.Array.ext a b
  have la : a.val.length = 6 := a.property
  have lb : b.val.length = 6 := b.property
  apply List.ext_getElem (by rw [la, lb])
  intro i hia hib
  have hi : i < 6 := by omega
  have e := congrArg (fun v : Link.Eth.Mac => v[i]'hi) h
  simp only [mac, Vector.getElem_ofFn] at e
  have ga : a.val.getD i 0#u8 = a.val[i] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hia]
    rfl
  have gb : b.val.getD i 0#u8 = b.val[i] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hib]
    rfl
  rw [ga, gb] at e
  exact ofWire_injective e

/-- The I/G bit of a read address is the low bit of the Rust's first
octet. -/
theorem isGroup_mac (a : Std.Array U8 6#usize) :
    Link.Eth.isGroup (mac a) = ((a.val.getD 0 0#u8).val % 2 == 1) := by
  simp only [Link.Eth.isGroup, mac, Vector.getElem_ofFn, ofWire_toNat]

theorem val_one : (1#u8).val = 1 := rfl

/-- The Rust's test of the first octet's I/G bit. -/
theorem low_bit_zero (x : U8) : (x &&& 1#u8) = 0#u8 ↔ x.val % 2 = 0 := by
  have h : (x &&& 1#u8).val = x.val % 2 := by
    rw [UScalar.val_and, val_one]
    exact Nat.and_one_is_mod x.val
  constructor
  · intro e
    have := congrArg UScalar.val e
    rw [h] at this
    exact this
  · intro e
    exact UScalar.eq_of_val_eq (by rw [h, e]; rfl)

/-- The broadcast address, all ones (`wire::BROADCAST`), reads as
`rfc/link`'s. -/
theorem mac_broadcast : mac wire.BROADCAST = Link.Eth.broadcast := by
  unfold wire.BROADCAST
  decide

/-- The Ethernet address of the all-nodes group, which is a group
address. -/
theorem all_nodes_mac : ∃ v, multicast_mac ALL_NODES = ok v ∧ Link.Eth.isGroup (mac v) = true := by
  unfold multicast_mac
  simp only [lift, bind_ok]
  generalize core.num.U128.to_be_bytes ALL_NODES = octets
  have l : octets.val.length = 16 := octets.property
  have at_ : ∀ (i : Usize) (h : i.val < 16),
      octets.index_usize i = ok (octets.val[i.val]'(by rw [l]; exact h)) := by
    intro i h
    simp [Array.index_usize, Array.getElem?_Usize_eq, List.getElem?_eq_getElem (l ▸ h)]
  rw [at_ 12#usize (by decide), at_ 13#usize (by decide), at_ 14#usize (by decide),
    at_ 15#usize (by decide)]
  simp only [bind_ok]
  refine ⟨_, rfl, ?_⟩
  rw [isGroup_mac, Array.make_val, List.getD_cons_zero]
  decide

/-- The answer of the translated `CodecMeaning.byte_array_eq_value` for
equal and for different addresses. -/
theorem eq_self (a : Std.Array U8 6#usize) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a a = ok true := by
  rw [CodecMeaning.byte_array_eq_value]
  simp

theorem eq_other {a b : Std.Array U8 6#usize} (h : a ≠ b) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b = ok false := by
  rw [CodecMeaning.byte_array_eq_value]
  have : a.val ≠ b.val := fun e => h (Aeneas.Std.Array.ext a b e)
  simp [this]

variable {M Pk Pks R B T D U : Type}
  (inst : memory.Memory M Pk Pks R B T D U) (self : machine.Link M Pk Pks R B T D U)

/-- IEEE 802.3 clause 4.2.4.1.1 a): the Rust takes every frame to the
station's own address. -/
theorem addressed_station : ipv4.Link.addressed inst self self.config.mac = ok true := by
  unfold ipv4.Link.addressed
  rw [eq_self]
  simp only [bind_ok, ↓reduceIte]

/-- IEEE 802.3 clause 4.2.4.1.1 b): the Rust takes every frame to the
broadcast address. -/
theorem addressed_broadcast : ipv4.Link.addressed inst self wire.BROADCAST = ok true := by
  unfold ipv4.Link.addressed
  by_cases own : wire.BROADCAST = self.config.mac
  · rw [own, eq_self]
    simp only [bind_ok, ↓reduceIte]
  · rw [eq_other own, eq_self]
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]

/-- The Rust drops every frame to an individual address other than the
station's. -/
theorem addressed_individual {dst : Std.Array U8 6#usize}
    (hi : Link.Eth.isGroup (mac dst) = false) (hne : dst ≠ self.config.mac) :
    ipv4.Link.addressed inst self dst = ok false := by
  obtain ⟨v, hv, hg⟩ := all_nodes_mac
  have nb : dst ≠ wire.BROADCAST := by
    rintro rfl
    rw [mac_broadcast] at hi
    exact absurd hi (by decide)
  have nv : dst ≠ v := by
    rintro rfl
    rw [hg] at hi
    exact Bool.noConfusion hi
  have first : dst.index_usize 0#usize = ok (dst.val.getD 0 0#u8) := by
    simp [Array.index_usize, Array.getElem?_Usize_eq, List.getD_eq_getElem?_getD]
  have even : (dst.val.getD 0 0#u8 &&& 1#u8) = 0#u8 := by
    rw [low_bit_zero]
    rw [isGroup_mac] at hi
    simp only [beq_eq_false_iff_ne, ne_eq] at hi
    omega
  unfold ipv4.Link.addressed
  rw [eq_other hne, eq_other nb, hv]
  simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
  rw [eq_other nv, first]
  simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, lift, even]

/-- The station's address recognition as the Rust keeps it: the link's own
individual address, as active group addresses the group addresses it takes,
and promiscuous receive mode off. Its individual address is one when the
configuration is valid (`Config::valid`: "an individual address: its group
bit is clear"), which `Link::new` checks. -/
noncomputable def recognition (hs : Link.Eth.isGroup (mac self.config.mac) = false) :
    Link.Eth.Recognition where
  station := mac self.config.mac
  station_individual := hs
  active m := by
    classical
    exact decide (Link.Eth.isGroup m = true ∧
      ∃ a, mac a = m ∧ ipv4.Link.addressed inst self a = ok true)
  active_group m h := by
    simp only [decide_eq_true_eq] at h
    exact h.1
  promiscuous := false

/-- IEEE 802.3 clause 4.2.4.1.1: the translated `addressed` takes exactly
the frames the station recognizes, for every destination. -/
theorem addressed_refines (hs : Link.Eth.isGroup (mac self.config.mac) = false)
    (dst : Std.Array U8 6#usize) (b : Bool) (hb : ipv4.Link.addressed inst self dst = ok b) :
    b = true ↔ (recognition inst self hs).Recognizes (mac dst) := by
  cases hg : Link.Eth.isGroup (mac dst) with
  | false =>
    rw [Link.Eth.Recognition.recognizes_individual _ rfl hg]
    show b = true ↔ mac dst = mac self.config.mac
    by_cases own : dst = self.config.mac
    · subst own
      rw [addressed_station] at hb
      have := Result.ok_injective hb
      subst this
      simp
    · rw [addressed_individual inst self hg own] at hb
      have := Result.ok_injective hb
      subst this
      exact ⟨fun h => Bool.noConfusion h, fun h => absurd (mac_injective h) own⟩
  | true =>
    constructor
    · intro t
      subst t
      refine .inr (.inr (.inr ?_))
      show (by classical exact decide (Link.Eth.isGroup (mac dst) = true ∧
        ∃ a, mac a = mac dst ∧ ipv4.Link.addressed inst self a = ok true)) = true
      simp only [decide_eq_true_eq]
      exact ⟨hg, dst, rfl, hb⟩
    · rintro (p | s | br | act)
      · exact Bool.noConfusion p
      · have : Link.Eth.isGroup (mac self.config.mac) = true := by
          change mac dst = mac self.config.mac at s
          rw [← s]
          exact hg
        rw [hs] at this
        exact Bool.noConfusion this
      · have e : dst = wire.BROADCAST := mac_injective (br.trans mac_broadcast.symm)
        subst e
        rw [addressed_broadcast] at hb
        exact (Result.ok_injective hb).symm
      · change (by classical exact decide (Link.Eth.isGroup (mac dst) = true ∧
          ∃ a, mac a = mac dst ∧ ipv4.Link.addressed inst self a = ok true)) = true at act
        simp only [decide_eq_true_eq] at act
        obtain ⟨-, a, ha, ok⟩ := act
        have e := mac_injective ha
        subst e
        rw [ok] at hb
        exact (Result.ok_injective hb).symm

#print axioms addressed_refines

end LinkRecognition
