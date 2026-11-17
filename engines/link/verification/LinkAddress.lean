import FictionetEngineLink
import LinkEngineSpec
import Library

open Aeneas Aeneas.Std Result

namespace LinkAddress

def byte (b : U8) : UInt8 := UInt8.ofBitVec b.bv

def interfaceId (id : Array U8 8#usize) : Vector UInt8 8 :=
  ⟨id.val.toArray.map byte, by simp⟩

def address (a : Array U8 16#usize) : LinkEngineSpec.Ip6 :=
  ⟨a.val.toArray.map byte, by simp⟩

theorem index_cases (i : Nat) (h : i < 16) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
    i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by
  omega

theorem link_local_address_spec (id : Array U8 8#usize) :
    ∃ out, fictionet_engine_link.link_local_address id = ok out ∧
      address out = LinkEngineSpec.makeAddress
        { config := { mac := Vector.replicate 6 0, ipv4 := [], interfaceId := interfaceId id } }
        (Vector.ofFn fun i => if i.val = 0 then 254 else if i.val = 1 then 128 else 0) := by
  unfold fictionet_engine_link.link_local_address
  obtain ⟨b0, h0, v0⟩ := Library.ok_of_spec (Array.index_usize_spec id 0#usize (by simp))
  obtain ⟨b1, h1, v1⟩ := Library.ok_of_spec (Array.index_usize_spec id 1#usize (by simp))
  obtain ⟨b2, h2, v2⟩ := Library.ok_of_spec (Array.index_usize_spec id 2#usize (by simp))
  obtain ⟨b3, h3, v3⟩ := Library.ok_of_spec (Array.index_usize_spec id 3#usize (by simp))
  obtain ⟨b4, h4, v4⟩ := Library.ok_of_spec (Array.index_usize_spec id 4#usize (by simp))
  obtain ⟨b5, h5, v5⟩ := Library.ok_of_spec (Array.index_usize_spec id 5#usize (by simp))
  obtain ⟨b6, h6, v6⟩ := Library.ok_of_spec (Array.index_usize_spec id 6#usize (by simp))
  obtain ⟨b7, h7, v7⟩ := Library.ok_of_spec (Array.index_usize_spec id 7#usize (by simp))
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, bind_ok]
  refine ⟨_, rfl, ?_⟩
  ext i
  rcases index_cases i (by omega) with h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h <;> subst i <;>
    simp [address, interfaceId, LinkEngineSpec.makeAddress,
    byte, v0, v1, v2, v3, v4, v5, v6, v7] <;> decide

theorem solicited_node_spec (a : Array U8 16#usize) :
    ∃ out, fictionet_engine_link.solicited_node a = ok out ∧
      address out = Link.Nd.solicitedNode (address a) := by
  unfold fictionet_engine_link.solicited_node
  obtain ⟨b13, h13, v13⟩ := Library.ok_of_spec (Array.index_usize_spec a 13#usize (by simp))
  obtain ⟨b14, h14, v14⟩ := Library.ok_of_spec (Array.index_usize_spec a 14#usize (by simp))
  obtain ⟨b15, h15, v15⟩ := Library.ok_of_spec (Array.index_usize_spec a 15#usize (by simp))
  simp only [h13, h14, h15, bind_ok]
  refine ⟨_, rfl, ?_⟩
  ext i
  rcases index_cases i (by omega) with h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h <;> subst i <;>
    simp [address, Link.Nd.solicitedNode, byte, v13, v14, v15] <;> decide

end LinkAddress

#print axioms LinkAddress.link_local_address_spec
#print axioms LinkAddress.solicited_node_spec
