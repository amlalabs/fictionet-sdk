import TcpLayer.Effect.Tcp.HostOpenActive
import TcpLayer.Effect.Tcp.FlushRowReset
import TcpLayer.Effect.Tcp.TcpErrorOf
import TcpLayer.Lemmas.Generation.Keep
import TcpLayer.Lemmas.Handshake.Open.ActiveMtu.FullSpec
import TcpLayer.Lemmas.Handshake.Specs.RowMatchesIncOfToHostLogEq

/-! # An active OPEN returns

`Tcp::host_open_active` returns at every device MTU, on any addresses: each
step it takes returns. The row's half (`open_active_with_mtu`) returns
whether it refuses the OPEN or takes it (`open_active_mtu_full_spec`, which
needs a positive device MSS, as `host_open_active` checks first); flushing
the row's owed reset returns while the owed ring has room
(`flush_row_reset_returns`); the next generation does not overflow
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

/-- Flushing a row's reset returns when, if the row owes a reset, the owed
ring has room for it. -/
theorem flush_row_reset_returns (laws : TcpStorageLaws mem) (s : Tcp M Bf Rn Rw Ow) (at_ : Usize)
    (hcap_pos : 0 < ((owedLaw laws).view s.owed).length)
    (hcap_ok : ((owedLaw laws).view s.owed).length ≤ Usize.max / 2)
    (hstart : s.owed_start.val < ((owedLaw laws).view s.owed).length)
    (hroom : ∀ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row) →
      row.reset ≠ conn.Reset.None → s.owed_len.val < ((owedLaw laws).view s.owed).length) :
    ∃ s', Tcp.flush_row_reset mem s at_ = ok s' := by
  obtain ⟨o, back, ho, hmut⟩ := laws.rows.1 s.rows at_
  cases o with
  | none => exact ⟨_, (TcpLayerFlushRowReset.flush_row_reset_effect mem s at_ _).mpr (.vacant hmut)⟩
  | some row =>
    cases hr : row.reset with
    | None => exact ⟨_, (TcpLayerFlushRowReset.flush_row_reset_effect mem s at_ _).mpr (.quiet hmut hr)⟩
    | Owed ends sq tos hop tsP tsV tsE =>
      obtain ⟨s', howe, -⟩ := TcpLayerTopHandshakeSpecs.owe_with_ts_spec laws
        { s with rows := back (some (TcpLayerFlushRowReset.flushed row)) }
        hcap_pos hcap_ok hstart (hroom row ho (by rw [hr]; nofun)) ends (.Reset sq) tos hop tsP tsV tsE
      exact ⟨_, (TcpLayerFlushRowReset.flush_row_reset_effect mem s at_ _).mpr (.owed hmut hr howe)⟩

/-- `Tcp::host_open_active` returns, on any addresses and at any device MTU,
when the rows have a count and the owed ring is well formed. -/
theorem host_open_active_returns (laws : TcpStorageLaws mem) (s : Tcp M Bf Rn Rw Ow)
    (now : U64) (row : Usize) (la : fictionet_core.addresses.Address) (lp : U16)
    (ra : fictionet_core.addresses.Address) (rp : U16) (mtu : U32) {n : Usize}
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    (hcap_pos : 0 < ((owedLaw laws).view s.owed).length)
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
  obtain ⟨o, _, ho, -⟩ := laws.rows.1 s.rows row
  rw [ho, bind_ok]
  cases o with
  | none => exact ⟨_, rfl⟩
  | some c =>
  simp only [core.option.Option.is_none, Option.isNone, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨bconf, hconf, -⟩ := TcpLayerTopHandshakeSpecs.connect_conflicts_spec laws.rows s n hcnt row
    { network := net, local_port := lp, remote_port := rp }
  rw [hconf, bind_ok]
  cases bconf with
  | true => exact ⟨_, rfl⟩
  | false =>
  simp only [Bool.false_eq_true, ↓reduceIte]
  -- Past the state's match: the refusal, then the row reusable, no owed
  -- reset to the ends, a positive device MSS; it flushes, takes the next
  -- generation and opens the row.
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
      obtain ⟨c0, hc0, hgen, -, hroom⟩ := hreus_iff.mp rfl
      obtain ⟨bowed, howed, -⟩ := TcpLayerTopHandshakeSpecs.owed_matches_ends_spec laws s
        { network := net, local_port := lp, remote_port := rp } hcap_ok hstart hlen
      simp only [↓reduceIte]
      rw [howed, bind_ok]
      cases bowed with
      | true => exact ⟨_, rfl⟩
      | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hzero : TcpEffect.deviceMss net mtu = 0#u64
      · simp only [hzero, ↓reduceIte]; exact ⟨_, rfl⟩
      by_cases hport : lp = 0#u16
      · simp only [hzero, hport, ↓reduceIte]; exact ⟨_, rfl⟩
      simp only [hzero, hport, ↓reduceIte]
      obtain ⟨s_fl, hfl⟩ := flush_row_reset_returns laws s row hcap_pos hcap_ok hstart
        (fun r hr hne => by
          rw [hc0] at hr; obtain rfl := Option.some.inj (ok_inj hr); exact hroom hne)
      rw [hfl, bind_ok]
      obtain ⟨g, hg, -⟩ := TcpLayerTopHandshakeOpen.next_generation_spec (g := s_fl.generation)
        (by rw [TcpLayerGeneration.flush_row_reset_generation hfl]; exact hgen)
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
