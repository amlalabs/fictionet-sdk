import TcpLayer.Lemmas.Start.RowPlaces
import TcpLayer.Effect.Tcp.HostOpenActive
import TcpLayer.Effect.Tcp.TcpErrorOf
import TcpLayer.Lemmas.Handshake.Open.ActiveMtu.FullSpec
import TcpLayer.Lemmas.RowsInvPlus.Host.FlushResets
import TcpLayer.Lemmas.Tier1.EndsInUse

/-! # An active OPEN returns

`Tcp::host_open_active` returns at every device MTU, on any addresses: each
step it takes returns. The row's half (`open_active_with_mtu`) returns
whether it refuses the OPEN or takes it (`open_active_mtu_full_spec`, which
needs a positive device MSS, as `host_open_active` checks first); queueing
the resets that leave first returns while the owed ring has room
(`flush_resets_first_returns`); the next generation does not overflow
(`row_reusable` refuses an OPEN at `u64::MAX`). Only the return is stated
here, not what the OPEN leaves in the host.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv
open TcpLayerScoreboard (ok_inj)

set_option autoImplicit false

namespace TcpLayerTopHandshakeOpenReturns

/-- The row's half of an active OPEN returns when the device MSS is positive:
it refuses the OPEN, or takes it. -/
theorem open_active_with_mtu_returns {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful iR iM)
    (c : conn.Conn B E) (ends : conn.Ends) (now generation : U64) (mtu : U32)
    (hpos : 0 < (TcpEffect.deviceMss ends.network mtu).val) :
    ∃ r, user.Conn.open_active_with_mtu iR iM eR eM c ends now generation mtu = ok r := by
  obtain ⟨o, href, -⟩ := TcpLayerTopHandshakeOpen.open_active_refusal_spec c ends
  cases o with
  | some e => exact ⟨_, TcpEffect.open_active_with_mtu_of_run iR iM eR eM (.refused href)⟩
  | none =>
    obtain ⟨c', hc'⟩ :=
      TcpLayerTopHandshakeOpenMtu.open_active_mtu_full_spec iR iM eR eM lw c ends now generation mtu
        hpos href
    exact ⟨_, hc'.1.1⟩

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

/-- `Tcp::host_open_active` returns, on any addresses and at any device MTU,
when the rows have a count and the owed ring is well formed. -/
theorem host_open_active_returns (laws : TcpStorageLaws mem) (s : Tcp M Bf Rn Rw Ow)
    (now : U64) (row : Usize) (la : fictionet_core.addresses.Address) (lp : U16)
    (ra : fictionet_core.addresses.Address) (rp : U16) (mtu : U32) {n : Usize}
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    (hcap_ok : ((owedLaw laws).view s.owed).length ≤ Usize.max / 2)
    (hstart : s.owed_start.val < ((owedLaw laws).view s.owed).length)
    (hlen : s.owed_len.val ≤ ((owedLaw laws).view s.owed).length) :
    ∃ r, Tcp.host_open_active mem s now row (la, lp) (ra, rp) mtu = ok r := by
  rw [TcpEffect.Tcp.host_open_active_eq]
  obtain ⟨onet, hnet⟩ := TcpLayerTopHandshakeOpen.network_of_spec la ra
  rw [hnet, bind_ok]
  cases onet with
  | none => exact ⟨_, rfl⟩
  | some net =>
  dsimp only
  obtain ⟨filled, memory⟩ := TcpEffect.Tcp.has_memory_returns laws s row
  rw [memory, bind_ok]
  cases filled with
  | false => exact ⟨_, rfl⟩
  | true =>
  obtain ⟨_, _, ho, -⟩ := laws.rows.1 s.rows row
  obtain ⟨c, rfl⟩ := TcpEffect.Tcp.row_of_has_memory memory ho
  simp only [↓reduceIte]
  obtain ⟨used, taken, -⟩ := TcpLayerTier1.ends_in_use_spec laws hcnt hcap_ok hstart hlen row
    { network := net, local_port := lp, remote_port := rp }
  rw [taken, bind_ok]
  cases used with
  | true => exact ⟨_, rfl⟩
  | false =>
  simp only [Bool.false_eq_true, ↓reduceIte, ho, bind_ok]
  -- Past the state's match: the refusal, then the row reusable, a positive
  -- device MSS and room for the resets that leave first; it queues them, takes
  -- the next generation and opens the row.
  cases hst : c.incarnation.state <;>
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] <;>
    try exact ⟨_, rfl⟩
  all_goals
    rw [TcpEffect.open_active_refusal_eq, bind_ok]
    split
    · obtain ⟨breus, hreus, hreus_iff⟩ := TcpLayerTopHandshakeSpecs.row_reusable_spec laws s row
      rw [hreus, bind_ok]
      cases breus with
      | false => exact ⟨_, rfl⟩
      | true =>
      obtain ⟨-, -, hgen, -⟩ := hreus_iff.mp rfl
      simp only [↓reduceIte]
      by_cases hzero : TcpEffect.deviceMss net mtu = 0#u64
      · simp only [hzero, ↓reduceIte]; exact ⟨_, rfl⟩
      by_cases hport : lp = 0#u16
      · simp only [hzero, hport, ↓reduceIte]; exact ⟨_, rfl⟩
      obtain ⟨resets, counts, -⟩ := TcpLayerTopRowsInvPlusHost.resets_first_spec laws s hcnt row
        { network := net, local_port := lp, remote_port := rp } 0
      have size := Slice.len_val ((owedLaw laws).view s.owed)
      obtain ⟨room, left, roomVal⟩ := Library.sub_ok (Slice.len ((owedLaw laws).view s.owed)) s.owed_len (size ▸ hlen)
      simp only [hzero, hport, ↓reduceIte, counts, (owedLaw laws).as_ref, left, bind_ok]
      by_cases full : resets > room
      · rw [ite_eq_left full]; exact ⟨_, rfl⟩
      rw [ite_eq_right full]
      obtain ⟨s_fl, hfl⟩ := TcpLayerTopRowsInvPlusHost.flush_resets_first_returns laws hstart hcap_ok hcnt counts (by
        have : ¬ room.val < resets.val := full
        omega) true
      rw [hfl, bind_ok]
      obtain ⟨g, hg, -⟩ := TcpLayerTopHandshakeOpen.next_generation_spec (g := s_fl.generation)
        (by rw [(TcpLayerTier1.resetsTaken_of_flush_first laws hfl).generation]; exact hgen)
      rw [hg, bind_ok]
      obtain ⟨o3, back3, -, hmut3⟩ := laws.rows.1 s_fl.rows row
      rw [hmut3, bind_ok]
      cases o3 with
      | none => exact ⟨_, rfl⟩
      | some c1 =>
      have hpos : 0 < (TcpEffect.deviceMss net mtu).val := by
        rcases Nat.eq_zero_or_pos (TcpEffect.deviceMss net mtu).val with h0 | h0
        · exact absurd (UScalar.eq_of_val_eq (by rw [h0]; rfl)) hzero
        · exact h0
      obtain ⟨⟨r, c2⟩, hoa⟩ := open_active_with_mtu_returns
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        (bufLaw laws) c1 { network := net, local_port := lp, remote_port := rp } now g mtu hpos
      simp only [uncurry_apply_pair]
      rw [TcpEffect.open_active_on_device_eq, hoa, bind_ok]
      simp only [uncurry_apply_pair]
      cases r with
      | Ok _ => exact ⟨_, rfl⟩
      | Err e =>
        dsimp only
        rw [TcpEffect.tcp_error_of_eq]
        cases e <;> simp only [bind_ok] <;> exact ⟨_, rfl⟩
    · rw [TcpEffect.tcp_error_of_eq]
      split <;> simp only [bind_ok] <;> exact ⟨_, rfl⟩

end TcpLayerTopHandshakeOpenReturns
