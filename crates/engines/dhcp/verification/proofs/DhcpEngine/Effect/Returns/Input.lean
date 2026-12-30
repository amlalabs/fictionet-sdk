import DhcpEngine.Effect.Returns.Replies

/-! # Receiving any reply preserves the clock bounds in every phase -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpEffect

set_option autoImplicit false

namespace DhcpReturns

variable {A B M O Q V W S E : Type} {read : core.convert.AsRef B (Slice U8)}
    {cl : core.clone.Clone B} {inst : Memory M B O Q V W S} {source : Entropy E}

local notation "State" => Client B M O Q V W S

variable {c : Client B M O Q V W S} {n : Nat}

open fictionet_proto_dhcp

private theorem index_returns (idx : dhcp.Index) (bytes : Slice U8) (ov : dhcp.Overload) :
    Returns (dhcp.Index.build idx bytes ov) := by
  by_cases small : bytes.len < dhcp.MIN_MESSAGE
  · simp only [dhcp.Index.build, small, ↓reduceIte]; exact ⟨_, rfl⟩
  by_cases large : bytes.len > dhcp.MAX_MESSAGE
  · simp only [dhcp.Index.build, small, large, ↓reduceIte]; exact ⟨_, rfl⟩
  have lo : 240 ≤ bytes.val.length := by have := DhcpRead.min_val; scalar_tac
  have hi : bytes.val.length ≤ 65507 := by have := DhcpRead.max_val; scalar_tac
  obtain ⟨out, run, -⟩ := DhcpIndex.build_spec idx bytes ov lo hi
  exact ⟨out, run⟩

theorem input_returns (ops : Supplied read cl inst) (draws : Draws source)
    (h : Bounds c 0) (e : E) (m : Received B) :
    Finishes 1 (Client.input read cl inst source c e m) := by
  unfold Client.input
  split
  · exact ⟨_, rfl, Bounds.more h (by decide)⟩
  obtain ⟨bytes, view⟩ := ops.payload m.payload
  obtain ⟨idx, build⟩ := index_returns c.index bytes m.reading.overload
  obtain ⟨⟨b, s⟩, check, hs⟩ := identified_returns ops
    (c := { c with index := idx }) (n := 0) (by exact h) m
  simp only [view, build, check, bind_ok, uncurry_apply_pair]
  have skip := Bounds.more hs (Nat.le_succ 0)
  split
  · cases s.phase <;> try exact ⟨_, rfl, skip⟩
    all_goals try exact answer_returns ops draws hs (by decide) e m
    · cases m.reading.kind <;> try exact ⟨_, rfl, skip⟩
      simp only [DhcpEngineValues.host_address_spec, bind_ok]
      split
      · obtain ⟨⟨server, t⟩, got, ht⟩ := word_returns ops hs m 54#u8
        simp only [got, bind_ok, uncurry_apply_pair]
        cases server with
        | none => exact ⟨_, rfl, Bounds.more ht (by decide)⟩
        | some id =>
          obtain ⟨⟨lease, u⟩, get, hu⟩ := duration_returns ops ht m 51#u8
          obtain ⟨⟨accept, v⟩, ran, hv⟩ := acceptable_returns ops hu m id lease
          simp only [get, ran, DhcpAddress.from_bits_eq, bind_ok, uncurry_apply_pair]
          split
          · exact (collect_returns ops hv m _).more (by decide)
          · exact ⟨_, rfl, Bounds.more hv (by decide)⟩
      · exact ⟨_, rfl, skip⟩
    · cases m.reading.kind <;> try exact ⟨_, rfl, skip⟩
      exact (inform_returns ops hs m).more (by decide)
  · exact ⟨_, rfl, skip⟩

end DhcpReturns
