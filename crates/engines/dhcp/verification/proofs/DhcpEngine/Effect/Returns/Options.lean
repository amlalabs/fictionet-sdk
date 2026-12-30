import DhcpEngine.Effect.Returns.Filter

/-! # Every part of a client message handles a short output buffer -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpClientEncode DhcpEncode

set_option autoImplicit false

namespace DhcpReturns

variable {w : dhcp.Writer}

theorem address_write (code : U8) (a : Option U32) (out : Slice U8) :
    Cursor w → Writes (write_address w code a out) := by
  intro hw
  cases a with
  | none => exact skip_write hw out true
  | some v =>
    obtain ⟨bytes, arr, -⟩ := u32_bytes_spec v
    simp only [write_address, arr, lift, bind_ok]
    exact put_returns hw _ _ _

theorem lease_write (lease : Option Duration) (out : Slice U8) :
    Cursor w → Writes (write_lease w lease out) := by
  intro hw
  cases lease with
  | none => exact skip_write hw out true
  | some d =>
    have bytes (x : U32) : Writes (do
        let a ← u32_bytes x
        let s ← lift (Std.Array.to_slice a)
        put w 51#u8 s out) := by
      obtain ⟨a, arr, -⟩ := u32_bytes_spec x
      simp only [arr, lift, bind_ok]
      exact put_returns hw _ _ _
    cases d <;> simp only [write_lease, bind_ok] <;> exact bytes _

theorem id_write (cfg : ClientConfig) (values out : Slice U8) :
    Cursor w → Writes (write_client_id cfg values w out) := by
  intro hw
  rw [write_client_id]
  cases cfg.client_id with
  | Absent => exact skip_write hw out true
  | Octets span =>
    obtain ⟨s, view, -⟩ := DhcpEngineClient.span_octets_spec values span
    simp only [view, bind_ok]
    exact put_returns hw _ _ _
  | Hardware =>
    obtain ⟨mac, read, val⟩ := DhcpEngineClient.hardware_spec cfg
    have short : mac.val.length ≤ 16 := by rw [val]; exact DhcpEngineSend.hwOf_length_le cfg
    obtain ⟨id, store, -⟩ := array_update_ok (Std.Array.repeat 17#usize 0#u8)
      0#usize cfg.htype (by decide)
    obtain ⟨n, add, nv⟩ := Library.ok_of_spec
      (Usize.add_spec (x := 1#usize) (y := mac.len) (by scalar_tac))
    obtain ⟨⟨s, back⟩, edit, info⟩ := Library.ok_of_spec
      (Std.Array.index_mut_SliceIndexRangeUsizeSlice.step id { start := 1#usize, «end» := n }
        (by scalar_tac) (by scalar_tac))
    simp only [WP.uncurry'] at info
    have len : s.val.length = mac.val.length := by
      have size : s.length = n.val - (1#usize).val := by grind only
      scalar_tac
    obtain ⟨bytes, sub, -⟩ := Library.ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
        { «end» := n } (Std.Array.to_slice (back mac))
        (by change n.val ≤ (Std.Array.to_slice (back mac)).val.length
            rw [to_slice_length]
            scalar_tac))
    simp only [read, bind_ok, store, add, edit, uncurry_apply_pair, copy_from_slice_ok s mac len,
      Std.Array.index_SliceIndexRangeToUsizeSlice, sub]
    exact put_returns hw _ _ _

theorem request_write (send : Send) (cfg : ClientConfig) (values out : Slice U8) :
    Cursor w → Writes (write_request_list send cfg values w out) := by
  intro hw
  rw [write_request_list]
  cases cfg.prl with
  | none => exact skip_write hw out true
  | some span =>
    obtain ⟨s, view, -⟩ := DhcpEngineClient.span_octets_spec values span
    cases send.prl <;> simp only [view, bind_ok]
    · exact skip_write hw out true
    · exact put_returns hw _ _ _
    · exact filtered_returns hw _ _

theorem extras_write (send : Send) (cfg : ClientConfig) (values out : Slice U8) :
    Cursor w → Writes (write_extras send cfg values w out) := by
  intro hw
  rw [write_extras]
  split
  · obtain ⟨bytes, arr, -⟩ := u16_bytes_spec cfg.maximum_size
    obtain ⟨updated, put, hw'⟩ := put_returns hw 57#u8 (Std.Array.to_slice bytes) out
    simp only [arr, lift, bind_ok, put, uncurry]
    split
    · cases cfg.vendor_class with
      | none => exact skip_write hw' _ true
      | some span =>
        obtain ⟨s, view, -⟩ := DhcpEngineClient.span_octets_spec values span
        simp only [view, bind_ok]
        exact put_returns hw' _ _ _
    · exact skip_write hw' _ false
  · exact skip_write hw out true

private theorem continue_write {act : Result (Bool × dhcp.Writer × Slice U8)}
    (writes : Writes act) {next : dhcp.Writer → Slice U8 → Result (Bool × dhcp.Writer × Slice U8)}
    (rest : ∀ w out, Cursor w → Writes (next w out)) :
    Writes (do
      let (b, w, out) ← act
      if b then next w out else ok (false, w, out)) := by
  obtain ⟨r, run, h⟩ := writes
  simp only [run, bind_ok, uncurry]
  split
  · exact rest _ _ h
  · exact skip_write h _ false

theorem tail_write (send : Send) (cfg : ClientConfig) (values out : Slice U8) :
    Cursor w → Writes (write_send_tail send cfg values w out) := by
  intro hw
  rw [write_send_tail]
  refine continue_write (request_write send cfg values out hw) ?_
  intro _ bytes h₁
  refine continue_write (extras_write send cfg values bytes h₁) ?_
  intro _ dst h₂
  rw [write_diagnostic]
  cases send.diagnostic <;> simp only [lift, bind_ok]
  · exact skip_write h₂ dst true
  · exact put_returns h₂ _ _ _
  · exact put_returns h₂ _ _ _

end DhcpReturns
