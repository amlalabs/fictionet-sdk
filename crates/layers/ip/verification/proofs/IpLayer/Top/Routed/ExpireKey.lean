import IpLayer.Lemmas.ExpireKey
import IpLayer.Top.Routed.Expire

/-! # The reassemblies an arriving fragment ends

`expire_key_routed`: what IP does before it takes a fragment, on a host with any static routes. The reassembly of the
fragment's datagram ends if it is due; when there is none, every one that is due ends. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerReassemble IpLayerExpire
open FictionetSpec.Ip.Host
open Machines (callNow_of_lt)

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- What is left at `clock` of the states `s` and `st` before a fragment of the datagram `k` is taken. -/
structure ExpiredKey (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (c₀ : Config) (h : Hosted) (clock : U64)
    (k : Key) (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (st : IpEvolvedState) (es : List IpNativeRoutedEv)
    (s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (st' : IpEvolvedState) : Prop
    extends Ended mem c₀ h clock s st es s' st' where
  /-- When `k` has a reassembly, that one alone can end. -/
  own : (∃ r, (k, r) ∈ st.q.reasm) → es = [] ∨ ∃ drops e,
    es = ((drops : List StackBoundary.Frame).map fun f => .evolved (.normal (.outTooBig clock.val f))) ++ [e] ∧
      e.reasmEnd = some (clock.val, k)
  /-- No reassembly of `k` that is due stays. -/
  unexpired : ∀ r, (k, r) ∈ st'.q.reasm → clock.val < r.deadline
  /-- When `k` had none, none at all that is due stays. -/
  none_due : (∀ r, (k, r) ∉ st.q.reasm) → ∀ e ∈ st'.q.reasm, clock.val < e.2.deadline

theorem expire_key_routed {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {c₀ : Config} {h : Hosted}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {st : IpEvolvedState} (at_ : RoutedAt mem c₀ h s st)
    {key : reasm.Key} (canonical : KeyCanonical key) {clock : U64} (later : s.host.now.val ≤ clock.val)
    (small : clock.val < U64.max) :
    ∃ s' es st', Ip.expire_key mem s key clock = ok s' ∧ ExpiredKey mem c₀ h clock (keyOf key) s st es s' st' := by
  obtain ⟨cfg, table⟩ := at_.inv.reasm
  obtain ⟨slots, octets, i, search⟩ := reasm_find_spec mem cfg s.reasm st.q.reasm key table canonical
  rw [expire_key_run mem s key clock i search.ok_eq]
  by_cases missing : i = s.reasm.count
  · rw [ite_eq_left missing]
    have none_ := search.missing missing
    obtain ⟨s', es, st', run, all⟩ := expire_routed at_ clock (by rwa [callNow_of_lt small])
    rw [callNow_of_lt small] at all
    exact ⟨s', es, st', run, { all with
      own := fun ⟨r, entry⟩ => absurd entry (none_ r)
      unexpired := fun r => all.none_due (_, r)
      none_due := fun _ => all.none_due }⟩
  · rw [ite_eq_right missing]
    have below : i.val < s.reasm.count.val :=
      Nat.lt_of_le_of_ne search.le_count fun same => missing (UScalar.eq_of_val_eq same)
    obtain ⟨_, r, slot⟩ := search.found below
    obtain ⟨slots', octets', due, inside, found⟩ := reasm_expired_at mem cfg s.reasm st.q.reasm i clock table below
    obtain rfl := Library.ok_inj (search.slots_ref.symm.trans found.slots_ref)
    rw [found.ok_eq, bind_ok]
    cases due with
    | false =>
      have open_ := slot.slot_matches.firstEq
      have wait := slot.slot_matches.timeoutEq
      have notDue := mt (fun due => found.expired_iff.mpr ⟨slot.active, due⟩) Bool.false_ne_true
      exact ⟨s, [], st, rfl, { Ended.refl at_ with
        own := fun _ => .inl rfl
        unexpired := fun r' entry => by rw [pairwise_unique_val table.pairwise entry slot.mem]; omega
        none_due := fun none_ => absurd slot.mem (none_ r) }⟩
    | true =>
      obtain ⟨s', drops, e, st', run, ended, named, _⟩ := at_.end_slot later small below table found
      rw [slot.key_eq] at named
      exact ⟨s', _, st', run, { ended with
        own := fun _ => .inr ⟨drops, e, rfl, named⟩
        unexpired := fun r' entry => by
          rw [ended.left] at entry
          have kept := of_decide_eq_true (List.mem_filter.mp entry).2
          exact (kept e (List.mem_append_right _ (List.mem_singleton.mpr rfl)) named).elim
        none_due := fun none_ => absurd slot.mem (none_ r) }⟩

end IpLayerTop
