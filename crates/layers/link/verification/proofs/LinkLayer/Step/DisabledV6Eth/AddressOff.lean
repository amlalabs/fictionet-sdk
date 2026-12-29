import LinkLayer.Effect.Discovery.DropOwedNa
import LinkLayer.Lemmas.Arp.SweepOwed
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Nd.Core.WithDest.Dest

/-! # Disabled Ethernet proof: an IPv6 address request changes nothing -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkLayerArp

set_option autoImplicit false

namespace LinkLayerDisabledV6Eth

variable {lm : _root_.Link.Calls.LinkMemory}

/-- With no IPv6 frame owed, `drop_owed_na` changes nothing. -/
private theorem drop_owed_na_none (s : lm.State) (address : U128) (start : s.owed_start.val < 8) (len : s.owed_len.val ≤ 8)
    (none : ∀ out, Owed.Nd out ∉ owedRing s) : discovery.Link.drop_owed_na lm.mem s address = ok s := by
  obtain ⟨final, sweep⟩ := sweep_total (gone := fun _ item => ok (LinkEffect.advertises address item)) (fun _ _ => ⟨_, rfl⟩) _ s
    0#usize start len (le_refl _)
  have same : final = s := sweep_none sweep start len fun item owed => by
    cases item with
    | Arp _ => rfl
    | Nd out => exact absurd owed (none out)
  rw [same] at sweep
  exact (LinkEffect.drop_owed_na_effect lm.mem _ _ _).mpr ⟨_, mem_owed_ref _, by rw [owed_slice_len]; exact sweep⟩

/-- Without IPv6, with no address of its own and no IPv6 frame owed, an IPv6 address request changes nothing. -/
theorem address_off (s : lm.State) (now : U64) (rq : fictionet_interface_packets.AddressRequest)
    (off : Link.ipv6_disabled lm.mem s = ok true) (own : s.nd.own_len = 0#usize)
    (start : s.owed_start.val < 8) (len : s.owed_len.val ≤ 8) (none : ∀ out, Owed.Nd out ∉ owedRing s) :
    discovery.Link.request lm.mem s now rq = ok s := by
  unfold discovery.Link.request
  cases rq with
  | Install addr anycast preferred valid =>
    dsimp only
    split
    · rfl
    · unfold discovery.Link.install
      obtain ⟨multicast, -⟩ := LinkLayerNdCore.is_multicast_spec addr
      rw [off, Std.bind_ok, multicast, Std.bind_ok]
      simp only [Bool.true_or, ↓reduceIte]
  | Withdraw addr =>
    dsimp only
    unfold discovery.Link.withdraw discovery.Link.withdraw_own
    obtain ⟨place, found⟩ := LinkLayerNdCore.own_place_spec s.nd addr (by rw [own]; decide)
    have last : place = s.nd.own_len := by
      have le : place.val ≤ s.nd.own_len.val := found.le
      rw [own] at le ⊢
      exact UScalar.eq_of_val_eq (Nat.le_zero.mp le)
    rw [drop_owed_na_none s addr start len none, Std.bind_ok, found.run, Std.bind_ok, ite_eq_left last]

end LinkLayerDisabledV6Eth
