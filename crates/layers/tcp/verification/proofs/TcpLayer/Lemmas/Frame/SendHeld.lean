import TcpLayer.Inv.TopInv.RowsInv

/-! # A row whose send room was written

A caller of the in-place SEND writes its octets in the free room of a row's
send ring before it makes the call (`Tcp::send_room`). That write changes the
ring's storage and nothing else: the start, the count of octets held, the
storage's length and the octets held stay. `SendHeld lw r r'` says `r'` is
`r` after such a write. No invariant reads the free room, so every clause of
a row carries over: `rowMatchesInc_of_sendHeld` and
`rowSlotWfWith_of_sendHeld` carry the two that read the send ring (its
octets, its well-formedness and its length); every other clause reads `r'`
as it reads `r`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopFrameSendHeld

/-- `r'` is `r` with the storage of its send ring replaced by one of the same
length that holds the same octets where the ring's octets lie. -/
def SendHeld {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    (lw : PoolProofs.Lawful bR bM) (r r' : conn.Conn Bf Rn) : Prop :=
  ∃ t : Bf, r' = { r with send_buffer := { r.send_buffer with storage := t } } ∧
    (lw.view t).length = (lw.view r.send_buffer.storage).length ∧
    ∀ k, k < r.send_buffer.len.val →
      ringByteAt lw r'.send_buffer k = ringByteAt lw r.send_buffer k

section
variable {Bf Rn : Type}
  {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
  {lw : PoolProofs.Lawful bR bM}

theorem SendHeld.refl (r : conn.Conn Bf Rn) : SendHeld lw r r :=
  ⟨r.send_buffer.storage, rfl, rfl, fun _ _ => rfl⟩

theorem SendHeld.symm {r r' : conn.Conn Bf Rn} (h : SendHeld lw r r') : SendHeld lw r' r := by
  obtain ⟨t, rfl, hl, hb⟩ := h
  exact ⟨r.send_buffer.storage, rfl, hl.symm, fun k hk => (hb k hk).symm⟩

theorem SendHeld.ringWf {r r' : conn.Conn Bf Rn} (h : SendHeld lw r r')
    (hw : RingWf lw r.send_buffer) : RingWf lw r'.send_buffer := by
  obtain ⟨t, rfl, hl, -⟩ := h
  obtain ⟨h1, h2, h3, h4⟩ := hw
  have e : (lw.view ({ r.send_buffer with storage := t } : ring.Ring Bf).storage).length =
      (lw.view r.send_buffer.storage).length := hl
  exact ⟨by rw [e]; exact h1, by rw [e]; exact h2, by rw [e]; exact h3, by rw [e]; exact h4⟩

theorem SendHeld.length {r r' : conn.Conn Bf Rn} (h : SendHeld lw r r') :
    (lw.view r'.send_buffer.storage).length = (lw.view r.send_buffer.storage).length := by
  obtain ⟨t, rfl, hl, -⟩ := h
  exact hl

/-- `RowMatchesInc` reads the send ring only through the octets it holds. -/
theorem rowMatchesInc_of_sendHeld
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM} {l : List (CallsEv Msg)} {nm : Nat}
    {r r' : conn.Conn Bf Rn} {inc : Inc Msg}
    (h : SendHeld lw r r') (m : RowMatchesInc deviceMtu lw lwE l nm r inc) :
    RowMatchesInc deviceMtu lw lwE l nm r' inc := by
  obtain ⟨t, rfl, -, hb⟩ := h
  exact { m with
    send_buf_bytes := fun hft => by
      obtain ⟨h1, h2⟩ := m.send_buf_bytes hft
      refine ⟨h1, fun k hk => ?_⟩
      rw [hb k hk]
      exact h2 k hk
    window_probe_sync := m.window_probe_sync.row_frame (fun four up => ⟨four, up⟩) rfl (TcpEffect.probing_frame rfl rfl) }

end

variable {M Bf Rn Rw Ow : Type}

/-- `RowSlotWfWith` reads the send ring only through its well-formedness and the
length of its storage. -/
theorem rowSlotWfWith_of_sendHeld
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : memory.Config}
    {m m' : Prop} {r r' : conn.Conn Bf Rn}
    (h : SendHeld (bufLaw laws) r r') (w : RowSlotWfWith laws config m r) (hm : m → m') :
    RowSlotWfWith laws config m' r' := by
  have hring := h.ringWf w.send_ring
  have hlen := h.length
  obtain ⟨t, rfl, -, -⟩ := h
  exact { w with
    send_ring := hring
    send_storage := by rw [hlen]; exact w.send_storage
    listener := fun hst => ⟨(w.listener hst).1, hm (w.listener hst).2⟩
    connected := fun hft => { w.connected hft with matched := hm (w.connected hft).matched } }

/-- The slot's `matched` clause carries over to the written row. -/
theorem lastIncMatched_of_sendHeld
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {last : Option (Inc Msg)} {l : List (CallsEv Msg)} {nm : Nat} {r r' : conn.Conn Bf Rn}
    (h : SendHeld (bufLaw laws) r r') (m : LastIncMatched deviceMtu laws last l nm r) :
    LastIncMatched deviceMtu laws last l nm r' := by
  obtain ⟨inc, h1, h2, h3⟩ := m
  refine ⟨inc, h1, rowMatchesInc_of_sendHeld h h2, ?_⟩
  obtain ⟨t, rfl, -, -⟩ := h
  exact h3

end TcpLayerTopFrameSendHeld
