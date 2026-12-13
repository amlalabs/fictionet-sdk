import FictionetStackCounted.upper_Transports_Insts_Fictionet_stackUpper_pull_loop0
import CoreProofs.Lemmas.CountedBound

/-! # Work of the stack's UDP report drain

`Transports::pull` takes UDP's reports until UDP answers `Nothing`
(`upper.rs`, the second loop, through `pull_udp_once`). As for the link
drain, the caller supplies a state predicate every UDP pull keeps and a rank
every pull that hands something up or takes a step lowers; each round is
UDP's pull and two counted steps. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_stack.Counted

variable {TM UM Buffer Runs TcpRows Owed Meta Payload UdpRows Addresses : Type}

private abbrev pullUdp (mem : fictionet_layer_udp.memory.Memory UM Meta Payload UdpRows Addresses) :=
  fictionet_layer_udp.Counted.Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull mem

/-- One `pull_udp_once`: a step and UDP's pull; it asks for another round
exactly when UDP handed something up or took a step. -/
theorem upper.pull_udp_once_work (mem : fictionet_layer_udp.memory.Memory UM Meta Payload UdpRows Addresses)
    (udp : fictionet_layer_udp.Udp UM Meta Payload UdpRows Addresses) (now : U64) (P : Nat)
    (pullCost : Bounded (pullUdp mem udp now) P) :
    Bounded (upper.pull_udp_once mem udp now) (1 + P) := by
  unfold upper.pull_udp_once
  apply Bounded.bind_tick
  rw [show P = P + 0 by rfl]
  apply Bounded.bind pullCost
  rintro ⟨p, udp1⟩
  cases p <;> exact Bounded.pure _

/-- **The UDP report drain**: at most one more round than the rank, each a
step, UDP's pull and a step. -/
theorem upper.drain_udp_work (mem : fictionet_layer_udp.memory.Memory UM Meta Payload UdpRows Addresses)
    (now : U64) (valid : fictionet_layer_udp.Udp UM Meta Payload UdpRows Addresses → Prop)
    (rank : fictionet_layer_udp.Udp UM Meta Payload UdpRows Addresses → Nat) (P : Nat)
    (pullCost : ∀ u, valid u → Bounded (pullUdp mem u now) P)
    (decreases : ∀ u p u' c, valid u → (pullUdp mem u now).run = ok ((p, u'), c) →
      p ≠ .Nothing → valid u' ∧ rank u' < rank u) :
    ∀ (s : upper.Transports TM UM Buffer Runs TcpRows Owed Meta Payload UdpRows Addresses)
      (more : Bool), valid s.udp →
      Bounded (upper.Transports.Insts.Fictionet_stackUpper.pull_loop1 mem s now more)
        ((rank s.udp + 1) * (P + 2)) := by
  intro s more holds
  generalize hk : rank s.udp = k
  induction k using Nat.strong_induction_on generalizing s more with
  | _ k ih =>
    subst hk
    rw [upper.Transports.Insts.Fictionet_stackUpper.pull_loop1]
    cases more with
    | false => exact Bounded.pure_le _ _
    | true =>
      simp only [↓reduceIte]
      have eq : (rank s.udp + 1) * (P + 2) = 1 + ((1 + P) + rank s.udp * (P + 2)) := by
        rw [Nat.add_mul, Nat.one_mul]
        omega
      rw [eq]
      apply Bounded.bind_tick
      apply Bounded.bind_dep (upper.pull_udp_once_work mem s.udp now P (pullCost s.udp holds))
      rintro ⟨more1, u⟩ c run
      unfold upper.pull_udp_once at run
      obtain ⟨_, c0, _, _, run, _⟩ := run_bind_inv_explicit run
      obtain ⟨⟨p, udp1⟩, c1, c2, pulled, run, _⟩ := run_bind_inv_explicit run
      cases p with
      | Nothing =>
        have e := (run_pure_value_ok run).1
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        rw [upper.Transports.Insts.Fictionet_stackUpper.pull_loop1]
        exact Bounded.pure_le _ _
      | Up x =>
        have e := (run_pure_value_ok run).1
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        obtain ⟨holdsNext, dec⟩ := decreases s.udp _ _ c1 holds pulled (by simp)
        apply (ih _ dec { s with udp := _ } true holdsNext rfl).mono
        exact Nat.mul_le_mul_right _ (by omega)
      | Taken =>
        have e := (run_pure_value_ok run).1
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        obtain ⟨holdsNext, dec⟩ := decreases s.udp _ _ c1 holds pulled (by simp)
        apply (ih _ dec { s with udp := _ } true holdsNext rfl).mono
        exact Nat.mul_le_mul_right _ (by omega)

end fictionet_stack.Counted
