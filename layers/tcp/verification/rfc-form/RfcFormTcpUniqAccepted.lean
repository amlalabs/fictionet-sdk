import RfcFormTcpUniqAnswers

/-! # The octets accepted are the same across `ProtoRel`

`acceptedBytes` gives each octet the receiver took its place in the peer's stream (RFC 9293 3.10.7.4). Two
readings of a host log that agree up to `ProtoRel` give the same ones. -/

open Machines
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpProtoSpec
namespace HostCalls
namespace Uniq

/-- Two walks over logs of one length agree if each step does. -/
theorem foldl_withPrefix_congr {β : Type} {f g : β → List Event × Event → β} {p₁ p₂ : List Event}
    (length : p₁.length = p₂.length)
    (step : ∀ k e₁ e₂, p₁[k]? = some e₁ → p₂[k]? = some e₂ →
      ∀ b, f b (p₁.take k, e₁) = g b (p₂.take k, e₂)) (b : β) :
    (withPrefix p₁).foldl f b = (withPrefix p₂).foldl g b := by
  suffices every : ∀ k, k ≤ p₁.length → (withPrefix (p₁.take k)).foldl f b = (withPrefix (p₂.take k)).foldl g b by
    have whole := every p₁.length (Nat.le_refl _)
    rwa [List.take_length, List.take_of_length_le (by rw [length])] at whole
  intro k
  induction k with
  | zero => intro _; rw [List.take_zero, List.take_zero]; rfl
  | succ k ih =>
    intro inside
    have at₁ : p₁[k]? = some p₁[k] := List.getElem?_eq_getElem (by omega)
    have at₂ : p₂[k]? = some (p₂[k]'(by omega)) := List.getElem?_eq_getElem (by omega)
    rw [withPrefix_take_snoc p₁ at₁, withPrefix_take_snoc p₂ at₂, withPrefix_snoc, withPrefix_snoc,
      List.foldl_append, List.foldl_append, ih (by omega)]
    exact step k _ _ at₁ at₂ _

/-- The two receive states agree on RCV.NXT and on the peer's FIN. -/
theorem RecvStateRel.edge {a₁ a₂ : Agreed} {p₁ p₂ : List Event} (h : RecvStateRel a₁ a₂ p₁ p₂) :
    (receiveState a₁ p₁).map (fun q => (q.next, q.fin, q.finDone)) =
      (receiveState a₂ p₂).map fun q => (q.next, q.fin, q.finDone) := by
  rcases h with same | ⟨-, q₁, q₂, at₁, at₂, next, -, fin₁, done₁, fin₂, done₂⟩
  · rw [same]
  · rw [at₁, at₂, Option.map_some, Option.map_some, next, fin₁, fin₂, done₁, done₂]

/-- The first arrival starts the receive state exactly if it is taken. -/
private theorem taken_first (a : Agreed) (r : Rx) : (receiveState a [.received r]).isSome = r.taken := by
  have run : receiveState a [.received r] = receiveStep a none ([], .received r) := rfl
  rw [run]
  unfold receiveStep receiveArrival
  cases taken : r.taken <;> simp [taken]

/-- Two valid logs that agree up to `ProtoRel` accepted the same octets, at the same places. -/
theorem acceptedBytes_protoRel {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {net₁ net₂ : Network} {tolPpm : Nat} {a₁ a₂ : Agreed} {p₁ p₂ : List Event}
    (valid₁ : ValidTraceUntimed cfgOf secret net₁ tolPpm a₁ p₁)
    (valid₂ : ValidTraceUntimed cfgOf secret net₂ tolPpm a₂ p₂)
    (rel : ProtoRel p₁ p₂) (scales : SynsWsConsistent p₁) : acceptedBytes a₁ p₁ = acceptedBytes a₂ p₂ := by
  have states (k : Nat) (le : k ≤ p₁.length) : RecvStateRel a₁ a₂ (p₁.take k) (p₂.take k) := by
    simpa using receiveState_rel (ext_p := []) valid₁ (by simpa using valid₂) rel scales k le
  unfold acceptedBytes
  refine congrArg Prod.snd (foldl_withPrefix_congr rel.length (fun k e₁ e₂ at₁ at₂ acc => ?_) _)
  have inside : k < p₁.length := (List.getElem?_eq_some_iff.mp at₁).1
  have before := (states k (by omega)).edge
  have after := (states (k + 1) inside).edge
  rw [withPrefix_take_snoc p₁ at₁, withPrefix_take_snoc p₂ at₂] at after
  have same : (∃ r₁ r₂, e₁ = .received r₁ ∧ e₂ = .received r₂ ∧ r₁.seg = r₂.seg ∧ r₁.taken = r₂.taken ∧
      receivePositions a₁ (p₁.take k) r₁ = receivePositions a₂ (p₂.take k) r₂) ∨
      (e₁ = e₂ ∧ ∀ r, e₁ ≠ .received r) := by
    rcases Nat.eq_zero_or_pos k with rfl | past
    · have first {r₁ r₂ : Rx} (is₁ : e₁ = .received r₁) (is₂ : e₂ = .received r₂) (seg : r₁.seg = r₂.seg) :
          r₁.taken = r₂.taken ∧
            receivePositions a₁ (p₁.take 0) r₁ = receivePositions a₂ (p₂.take 0) r₂ := by
        subst is₁ is₂
        refine ⟨?_, ?_⟩
        · have started := congrArg Option.isSome after
          rw [Option.isSome_map, Option.isSome_map] at started
          exact (taken_first a₁ r₁).symm.trans (started.trans (taken_first a₂ r₂))
        · rw [List.take_zero, List.take_zero]
          have none_ : (peerSyn []).isNone = true := rfl
          unfold receivePositions
          simp only [none_, ite_true, seg]
      rcases rel.event at₁ at₂ with rfl | ⟨r₁, r₂, is₁, is₂, seg, -⟩
      · cases e₁ with
        | received r => exact .inl ⟨r, r, rfl, rfl, rfl, first rfl rfl rfl⟩
        | _ => exact .inr ⟨rfl, fun _ is => by cases is⟩
      · exact .inl ⟨r₁, r₂, is₁, is₂, seg, first is₁ is₂ seg⟩
    · obtain rfl : e₁ = e₂ := by
        have := rel.getElem?_pos past
        rw [at₁, at₂] at this
        exact Option.some.inj this
      cases e₁ with
      | received r =>
        refine .inl ⟨r, r, rfl, rfl, rfl, rfl, receivePositions_congr r (peerSyn_isSome_protoRel (rel.take k))
          (ourSyns_protoRel (rel.take k)) ?_⟩
        simpa using sentAcks_eq (ext_p := []) valid₁ (by simpa using valid₂) rel scales k (by omega)
      | _ => exact .inr ⟨rfl, fun _ is => by cases is⟩
  rcases same with ⟨r₁, r₂, rfl, rfl, seg, taken, positions⟩ | ⟨rfl, other⟩
  · dsimp only
    rw [seg, taken, positions]
    generalize receiveState a₁ (p₁.take k) = b₁ at before ⊢
    generalize receiveState a₂ (p₂.take k) = b₂ at before ⊢
    generalize receiveState a₁ (p₁.take k ++ [.received r₁]) = c₁ at after ⊢
    generalize receiveState a₂ (p₂.take k ++ [.received r₂]) = c₂ at after ⊢
    have open_ {x y : Option ReceiveState} (same : x.map (fun q => (q.next, q.fin, q.finDone)) =
        y.map fun q => (q.next, q.fin, q.finDone)) : (x = none ∧ y = none) ∨ ∃ n f d q q',
          x = some ⟨n, q, f, d⟩ ∧ y = some ⟨n, q', f, d⟩ := by
      rcases x with _ | ⟨_, _, _, _⟩ <;> rcases y with _ | ⟨_, _, _, _⟩ <;> cases same
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr ⟨_, _, _, _, _, rfl, rfl⟩
    rcases open_ before with ⟨rfl, rfl⟩ | ⟨_, _, _, _, _, rfl, rfl⟩ <;>
      rcases open_ after with ⟨rfl, rfl⟩ | ⟨_, _, _, _, _, rfl, rfl⟩ <;> rfl
  · cases e₁ with
    | received r => exact (other r rfl).elim
    | _ => rfl

end Uniq
end HostCalls
end TcpProtoSpec
