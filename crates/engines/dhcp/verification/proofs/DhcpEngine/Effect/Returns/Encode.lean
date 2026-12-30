import DhcpEngine.Effect.Returns.Options

/-! # Calling either DHCP client encoder on any buffer -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpClientEncode DhcpEncode DhcpRead DhcpWriter

set_option autoImplicit false

namespace DhcpReturns

def Started (call : Result (Option dhcp.Writer × Slice U8)) : Prop :=
  ∃ r, call = ok r ∧ ∀ w, r.1 = some w → Cursor w

private theorem more {act : Result (Bool × dhcp.Writer × Slice U8)}
    (writes : Writes act)
    {next : dhcp.Writer → Slice U8 → Result (Option dhcp.Writer × Slice U8)}
    (rest : ∀ w out, Cursor w → Started (next w out)) :
    Started (do
      let (b, w, out) ← act
      if b then next w out else ok (none, out)) := by
  obtain ⟨r, eq, h⟩ := writes
  simp only [eq, bind_ok, uncurry]
  split
  · exact rest _ _ h
  · exact ⟨_, rfl, fun _ he => nomatch he⟩

variable {B M O Q V W S : Type} {inst : Memory M B O Q V W S}
    (values : Total inst.coreconvertAsRefSelf_ValuesSliceU8Inst.as_ref)
    (c : Client B M O Q V W S) (s : Send) (out : Slice U8)

include values

theorem start_cursor : Started (Client.start_encode inst c s out) := by
  obtain ⟨v, view⟩ := values c.values
  obtain ⟨fixed⟩ := fixed_spec s c.config
  obtain ⟨⟨r, o⟩, start, hw⟩ :=
    start_returns fixed.fixed fixed.overload noSlice noSlice out
  obtain ⟨k, msg, -⟩ := message_type_spec s.kind
  unfold noSlice at start
  simp only [Client.start_encode, view, fixed.result, lift, bind_ok, start, uncurry_apply_pair]
  cases r with
  | Err e => exact ⟨_, rfl, fun _ he => nomatch he⟩
  | Ok w =>
    simp only [msg, bind_ok]
    refine more (put_returns (hw w rfl) _ _ _) ?_
    intro w₁ o₁ h₁
    refine more (id_write _ _ _ h₁) ?_
    intro w₂ o₂ h₂
    refine more (address_write _ _ _ h₂) ?_
    intro w₃ o₃ h₃
    refine more (address_write _ _ _ h₃) ?_
    intro w₄ o₄ h₄
    refine more (lease_write _ _ h₄) ?_
    intro w₅ o₅ h₅
    refine more (tail_write _ _ _ _ h₅) ?_
    intro w₆ o₆ h₆
    refine ⟨_, rfl, ?_⟩
    intro w' eq
    exact Option.some.inj eq ▸ h₆

theorem start_encode_returns : Returns (Client.start_encode inst c s out) := by
  obtain ⟨r, h, -⟩ := start_cursor values c s out
  exact ⟨r, h⟩

theorem encode_returns : Returns (Client.encode inst c s out) := by
  obtain ⟨⟨r, o⟩, h, hw⟩ := start_cursor values c s out
  rw [Client.encode, h, bind_ok₂]
  cases r with
  | none => exact ⟨_, rfl⟩
  | some w =>
    obtain ⟨⟨result, bytes⟩, finish⟩ := finish_returns (hw w rfl) 300#usize o
    simp only [finish, bind_ok, uncurry_apply_pair]
    cases result <;> exact ⟨_, rfl⟩

end DhcpReturns
