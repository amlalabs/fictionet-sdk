import TcpLayerTopInv

/-! # Base case (`Tcp.new`) and Check B2 witness (`tcp_starts_net_default`)

Proves:
* Per-function thin `*_spec` lemmas for `memory.MAX_HALF`, `memory.layout`,
  `memory.buffers_fit`, `conn.Conn.reset_closed_in_place`, `memory.reset_rows`,
  and `Tcp.new`.
* `tcp_new_inv`: for EVERY configuration `config`, arenas `arenas`, and ISN key
  `key` accepted by `Tcp.new mem config arenas key = ok (some s₀)`, under ONLY
  the four `StorageLaws` (`SliceLawful` × 3 + `RowsLawful`), `TcpTopRel` holds
  at `(s₀, [], [])`.
* `tcp_starts_net_default`: Check B2 closed witness proving `∃ s, Tcp.new ... = ok (some s)`
  on `net`'s real default TCP configuration (proved directly on the foundations).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopStart

open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok)

/-! ## Per-function thin `*_spec` lemmas -/

theorem max_half_spec {m : Usize} (h : memory.MAX_HALF = ok m) :
    m.val = Usize.max / 2 := by
  unfold memory.MAX_HALF at h
  obtain ⟨z, hz, hzv⟩ := UScalar.div_spec (x := core.num.Usize.MAX) (y := 2#usize) (by decide)
  rw [h] at hz
  obtain rfl := ok_inj hz
  have h2 : (2#usize).val = 2 := by decide
  have hmax : (core.num.Usize.MAX : Usize).val = Usize.max := by scalar_tac
  rw [h2, hmax] at hzv
  exact hzv

theorem layout_spec {config : memory.Config} {lay : memory.Layout}
    (h : memory.layout config = ok lay) :
    lay.rows = config.connections ∧
    lay.receive_bytes = config.receive_bytes ∧
    lay.send_bytes = config.send_bytes ∧
    lay.runs = config.runs ∧
    lay.owed = config.resets := by
  unfold memory.layout at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain rfl := ok_inj h
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem ring_capacity_spec {B : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (lw : PoolProofs.Lawful bR bM) (r : ring.Ring B) (cap : Usize)
    (h : ring.Ring.capacity bR bM r = ok cap) :
    cap.val = (lw.view r.storage).length := by
  unfold ring.Ring.capacity at h
  rw [lw.as_ref, bind_ok] at h
  obtain rfl := ok_inj h
  exact Slice.len_val _

private theorem runs_capacity_spec {E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lw : PoolProofs.Lawful eR eM) (r : assemble.Runs E) (cap : Usize)
    (h : assemble.Runs.capacity eR eM r = ok cap) :
    cap.val = (lw.view r.rows).length := by
  unfold assemble.Runs.capacity at h
  rw [lw.as_ref, bind_ok] at h
  obtain rfl := ok_inj h
  exact Slice.len_val _

private theorem shift_for_loop_spec (capacity : Usize) (shift : U8)
    (fuel : Nat) (hfuel : 14 - shift.val ≤ fuel) (hsh : shift.val ≤ 14)
    (s : U8) (h : output.shift_for_loop capacity shift = ok s) :
    s.val = tcpShiftFor.go capacity.val shift.val := by
  induction fuel generalizing shift with
  | zero =>
    have h14 : shift.val = 14 := by omega
    unfold output.shift_for_loop at h
    obtain ⟨i, -, h⟩ := bind_ok_inv h
    have hlt : ¬ (shift < 14#u8) := by
      intro hlt; have : shift.val < (14#u8).val := hlt; simp at this; omega
    simp only [hlt, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
    obtain rfl := ok_inj h
    unfold tcpShiftFor.go
    simp [h14]
  | succ fuel ih =>
    unfold output.shift_for_loop at h
    obtain ⟨i, hi, h⟩ := bind_ok_inv h
    have hnb : 32 ≤ System.Platform.numBits := by
      rcases System.Platform.numBits_eq with e | e
      · rw [e]
      · rw [e]; decide
    have hi_val : i.val = 65535 <<< shift.val := by
      obtain ⟨z, hz, hzv, _⟩ := TcpLayerScoreboard.ok_of_spec
        (UScalar.ShiftLeft_spec (x := 65535#usize) (y := shift) (UScalar.size UScalarTy.Usize)
          (by simp [UScalarTy.numBits]; omega) rfl)
      rw [hi] at hz
      rw [ok_inj hz, hzv]
      have h65535 : (65535#usize).val = 65535 := by decide
      rw [h65535, Nat.shiftLeft_eq]
      have hsz : UScalar.size UScalarTy.Usize = 2 ^ System.Platform.numBits := by
        rw [UScalar.size_def]; rfl
      rw [hsz]
      have h1 : 2 ^ shift.val ≤ 2 ^ 14 := Nat.pow_le_pow_right (by omega) hsh
      have h2 : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := Nat.pow_le_pow_right (by omega) hnb
      exact Nat.mod_eq_of_lt (by omega)
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      have h14 : shift.val < 14 := hcond.1
      have hlt : i.val < capacity.val := hcond.2
      obtain ⟨shift1, hsh1, h⟩ := bind_ok_inv h
      have hsh1v : shift1.val = shift.val + 1 := by
        have := UScalar.add_spec (x := shift) (y := 1#u8) (by scalar_tac)
        obtain ⟨r, hr, hrv⟩ := TcpLayerScoreboard.ok_of_spec this
        rw [hsh1] at hr; rw [ok_inj hr, hrv]; simp
      have hrec := ih shift1 (by omega) (by omega) h
      rw [hrec, hsh1v]
      conv_rhs => unfold tcpShiftFor.go
      have hge1 : ¬ (shift.val ≥ 14) := by omega
      have hge2 : ¬ ((65535 <<< shift.val) ≥ capacity.val) := by omega
      simp [hge1, hge2]
    · rename_i hcond
      obtain rfl := ok_inj h
      simp only [Bool.and_eq_true, decide_eq_true_eq, not_and_or] at hcond
      conv_rhs => unfold tcpShiftFor.go
      rcases hcond with h14 | hlt
      · have hge1 : shift.val ≥ 14 := by
          have : ¬ (shift.val < (14#u8).val) := h14
          simp at this; omega
        simp [hge1]; omega
      · by_cases h14 : shift.val ≥ 14
        · simp [h14]; omega
        · have hge2 : (65535 <<< shift.val) ≥ capacity.val := by
            have : ¬ (i.val < capacity.val) := hlt
            omega
          simp [h14, hge2]

/-- Thin spec for `output.shift_for` against `RfcFormTcpReading.tcpShiftFor`. -/
theorem output_shift_for_spec (capacity : Usize) (s : U8)
    (h : output.shift_for capacity = ok s) :
    s.val = tcpShiftFor capacity.val :=
  shift_for_loop_spec capacity 0#u8 14 (by simp) (by simp) s h

private theorem buffers_fit_loop_spec {B E R : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {rowsI : fictionet_core.layer.Rows R (conn.Conn B E)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (rows : R) (lay : memory.Layout) (count at_ : Usize)
    (fuel : Nat) (hfuel : count.val - at_.val ≤ fuel)
    (h : memory.buffers_fit_loop bR bM eR eM rowsI rows lay count at_ = ok true) :
    ∀ i : Usize, at_.val ≤ i.val → i.val < count.val →
      ∀ row : conn.Conn B E, rowsI.row rows i = ok (some row) →
        lay.receive_bytes.val ≤ (lwB.view row.recv.buffer.storage).length ∧
        (lwB.view row.recv.buffer.storage).length ≤ Usize.max / 2 ∧
        lay.send_bytes.val ≤ (lwB.view row.send.buffer.storage).length ∧
        (lwB.view row.send.buffer.storage).length ≤ Usize.max / 2 ∧
        lay.runs.val ≤ (lwE.view row.recv.early.rows).length ∧
        lay.runs.val ≤ (lwE.view row.sacked.rows).length ∧
        tcpShiftFor (lwB.view row.recv.buffer.storage).length = tcpShiftFor lay.receive_bytes.val := by
  induction fuel generalizing at_ with
  | zero =>
    intro i hi1 hi2; omega
  | succ fuel ih =>
    unfold memory.buffers_fit_loop at h
    split at h
    · rename_i hlt
      have hltv : at_.val < count.val := hlt
      obtain ⟨o, ho, h⟩ := bind_ok_inv h
      cases o with
      | none =>
        obtain ⟨at1, hat1, h⟩ := bind_ok_inv h
        have hat1v : at1.val = at_.val + 1 := add_ok at_ 1#usize at1 hat1
        intro i hi1 hi2 row hrow
        by_cases heq : i.val = at_.val
        · have hieq : i = at_ := UScalar.eq_of_val_eq heq
          subst hieq
          rw [ho] at hrow
          cases ok_inj hrow
        · exact ih at1 (by omega) h i (by omega) hi2 row hrow
      | some row0 =>
        obtain ⟨rx_cap, hrx, h⟩ := bind_ok_inv h
        obtain ⟨tx_cap, htx, h⟩ := bind_ok_inv h
        obtain ⟨mh, hmh, h⟩ := bind_ok_inv h
        have hrxv := ring_capacity_spec lwB row0.recv.buffer rx_cap hrx
        have htxv := ring_capacity_spec lwB row0.send.buffer tx_cap htx
        have hmhv := max_half_spec hmh
        split at h
        · exact absurd (ok_inj h) (by decide)
        · rename_i hbuf_ok
          obtain ⟨sh1, hsh1, h⟩ := bind_ok_inv h
          obtain ⟨sh2, hsh2, h⟩ := bind_ok_inv h
          split at h
          · exact absurd (ok_inj h) (by decide)
          · rename_i hsh_ok
            obtain ⟨ecap, hecap, h⟩ := bind_ok_inv h
            have hecapv := runs_capacity_spec lwE row0.recv.early ecap hecap
            split at h
            · exact absurd (ok_inj h) (by decide)
            · rename_i he_ok
              obtain ⟨scap, hscap, h⟩ := bind_ok_inv h
              have hscapv := runs_capacity_spec lwE row0.sacked scap hscap
              split at h
              · exact absurd (ok_inj h) (by decide)
              · rename_i hs_ok
                obtain ⟨at1, hat1, h⟩ := bind_ok_inv h
                have hat1v : at1.val = at_.val + 1 := add_ok at_ 1#usize at1 hat1
                intro i hi1 hi2 row hrow
                by_cases heq : i.val = at_.val
                · have hieq : i = at_ := UScalar.eq_of_val_eq heq
                  subst hieq
                  rw [ho] at hrow
                  obtain rfl := Option.some.inj (ok_inj hrow)
                  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hbuf_ok
                  have h1 : ¬ (rx_cap.val < lay.receive_bytes.val) := hbuf_ok.1.1.1
                  have h2 : ¬ (mh.val < rx_cap.val) := hbuf_ok.1.1.2
                  have h3 : ¬ (tx_cap.val < lay.send_bytes.val) := hbuf_ok.1.2
                  have h4 : ¬ (mh.val < tx_cap.val) := hbuf_ok.2
                  have h5 : ¬ (ecap.val < lay.runs.val) := he_ok
                  have h6 : ¬ (scap.val < lay.runs.val) := hs_ok
                  have hsheq : sh1 = sh2 := by
                    simp only [bne_iff_ne, ne_eq, not_not] at hsh_ok
                    exact hsh_ok
                  have hshv : tcpShiftFor (lwB.view row0.recv.buffer.storage).length =
                      tcpShiftFor lay.receive_bytes.val := by
                    rw [← hrxv, ← output_shift_for_spec rx_cap sh1 hsh1,
                        ← output_shift_for_spec lay.receive_bytes sh2 hsh2, hsheq]
                  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, hshv⟩
                · exact ih at1 (by omega) h i (by omega) hi2 row hrow
    · rename_i hge
      have hgev : ¬ (at_.val < count.val) := hge
      intro i hi1 hi2; omega

theorem buffers_fit_spec {B E R : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {rowsI : fictionet_core.layer.Rows R (conn.Conn B E)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    {rows : R} {lay : memory.Layout} {count : Usize}
    (hcnt : rowsI.count rows = ok count)
    (h : memory.buffers_fit bR bM eR eM rowsI rows lay = ok true) :
    ∀ i : Usize, i.val < count.val →
      ∀ row : conn.Conn B E, rowsI.row rows i = ok (some row) →
        lay.receive_bytes.val ≤ (lwB.view row.recv.buffer.storage).length ∧
        (lwB.view row.recv.buffer.storage).length ≤ Usize.max / 2 ∧
        lay.send_bytes.val ≤ (lwB.view row.send.buffer.storage).length ∧
        (lwB.view row.send.buffer.storage).length ≤ Usize.max / 2 ∧
        lay.runs.val ≤ (lwE.view row.recv.early.rows).length ∧
        lay.runs.val ≤ (lwE.view row.sacked.rows).length ∧
        tcpShiftFor (lwB.view row.recv.buffer.storage).length = tcpShiftFor lay.receive_bytes.val := by
  unfold memory.buffers_fit at h
  rw [hcnt, bind_ok] at h
  intro i hi row hrow
  exact buffers_fit_loop_spec lwB lwE rows lay count 0#usize count.val (by simp) h
    i (Nat.zero_le _) hi row hrow

/-- Thin spec for `conn.Conn.reset_closed_in_place` using named projections only. -/
theorem reset_closed_in_place_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run))
    (eM : core.convert.AsMut E (Slice assemble.Run))
    (row row' : conn.Conn B E)
    (h : conn.Conn.reset_closed_in_place bR bM eR eM row = ok row') :
    row'.state = conn.State.Closed ∧
    row'.owes = false ∧
    row'.cold_mask = 0#u8 ∧
    row'.now = 0#u64 ∧
    row'.ack_delay_ms = 0#u64 ∧
    row'.timers = conn.Timers.NONE ∧
    row'.reset = conn.Reset.None ∧
    row'.reports = conn.Reports.EMPTY ∧
    row'.challenge = conn.ChallengeLimit.DEFAULT ∧
    row'.recv.buffer.storage = row.recv.buffer.storage ∧
    row'.recv.buffer.start = 0#usize ∧
    row'.recv.buffer.len = 0#usize ∧
    row'.send.buffer.storage = row.send.buffer.storage ∧
    row'.send.buffer.start = 0#usize ∧
    row'.send.buffer.len = 0#usize ∧
    row'.recv.early.rows = row.recv.early.rows ∧
    row'.recv.early.len = 0#usize ∧
    row'.sacked.rows = row.sacked.rows ∧
    row'.sacked.len = 0#usize ∧
    row'.send.una = seq.CYCLE ∧
    row'.send.max = seq.CYCLE ∧
    row'.recv.next = seq.CYCLE ∧
    row'.recv.edge = seq.CYCLE ∧
    row'.keep_alive_ms = seq.FAR ∧
    row'.user_timeout_ms = seq.FAR ∧
    row'.keep_alive_at = seq.FAR ∧
    row'.user_timeout_at = seq.FAR ∧
    row'.reopen.tw_at_far = false ∧
    row'.idle = conn.Idle.Off ∧
    row'.keep_alive_owed = conn.KeepAlive.No ∧
    row'.rtt_config =
      { granularity := 1#u64, initial_rto := 1000#u64,
        minimum := 1000#u64, maximum := some 60000#u64 } ∧
    row'.retrans = conn.RetransLimits.DEFAULT ∧
    ColdMaskSound row' := by
  unfold conn.Conn.reset_closed_in_place at h
  obtain ⟨rc, hrc, h⟩ := bind_ok_inv h
  unfold fictionet_core.rtt.TcpConfig.Insts.CoreDefaultDefault.default at hrc
  obtain rfl := ok_inj hrc
  obtain ⟨s, hs, h⟩ := bind_ok_inv h
  obtain ⟨r, hr, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨cg, hcg, h⟩ := bind_ok_inv h
  obtain ⟨rs, hrs, h⟩ := bind_ok_inv h
  obtain ⟨rk, hrk, h⟩ := bind_ok_inv h
  obtain rfl := ok_inj h
  unfold conn.ReopenState.NONE at hrs
  obtain ⟨_, _, hrs⟩ := bind_ok_inv hrs
  obtain rfl := ok_inj hrs
  have hcg_rec : cg.recovery = congestion.Recovery.None := by
    unfold congestion.Congestion.new at hcg
    obtain ⟨_, _, hcg⟩ := bind_ok_inv hcg
    obtain ⟨_, _, hcg⟩ := bind_ok_inv hcg
    obtain rfl := ok_inj hcg
    rfl
  unfold conn.Sending.reset_empty ring.Ring.clear at hs
  obtain ⟨sb, hsb, hs⟩ := bind_ok_inv hs
  obtain rfl := ok_inj hsb
  obtain rfl := ok_inj hs
  unfold conn.Receiving.reset_empty ring.Ring.clear assemble.Runs.clear at hr
  obtain ⟨rb, hrb, hr⟩ := bind_ok_inv hr
  obtain rfl := ok_inj hrb
  obtain ⟨re, hre, hr⟩ := bind_ok_inv hr
  obtain rfl := ok_inj hre
  obtain rfl := ok_inj hr
  unfold assemble.Runs.clear at hrk
  obtain rfl := ok_inj hrk
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, ?_⟩
  constructor <;> intro hcm <;>
    simp [coldTx, coldRx, hcg_rec, conn.EcnState.OFF, conn.SendCold.EMPTY, conn.Cc.DEFAULT,
      conn.RetransLimits.DEFAULT, conn.RecvCold.EMPTY] at hcm

private theorem reset_rows_loop_spec {B E R : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {rowsI : fictionet_core.layer.Rows R (conn.Conn B E)}
    (hRows : Machines.Storage.RowsLawful rowsI)
    (rows rows' : R) (count at_ : Usize)
    (fuel : Nat) (hfuel : count.val - at_.val ≤ fuel)
    (h : memory.reset_rows_loop bR bM eR eM rowsI rows count at_ = ok rows') :
    rowsI.count rows' = rowsI.count rows ∧
    (∀ i : Usize, i.val < at_.val → rowsI.row rows' i = rowsI.row rows i) ∧
    (∀ i : Usize, at_.val ≤ i.val → i.val < count.val →
      ∀ row' : conn.Conn B E, rowsI.row rows' i = ok (some row') →
        ∃ row, rowsI.row rows i = ok (some row) ∧
          conn.Conn.reset_closed_in_place bR bM eR eM row = ok row') := by
  induction fuel generalizing rows at_ with
  | zero =>
    unfold memory.reset_rows_loop at h
    have hge : ¬ (at_ < count) := fun hlt => by
      have : at_.val < count.val := hlt; omega
    simp only [hge, ↓reduceIte] at h
    obtain rfl := ok_inj h
    exact ⟨rfl, fun _ _ => rfl, fun _ _ _ _ _ => by omega⟩
  | succ fuel ih =>
    unfold memory.reset_rows_loop at h
    split at h
    · rename_i hlt
      have hltv : at_.val < count.val := hlt
      obtain ⟨⟨o, back⟩, hmut, h⟩ := bind_ok_inv h
      obtain ⟨o0, back0, hrow0, hmut0⟩ := hRows.1 rows at_
      rw [hmut0] at hmut
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hmut)
      obtain ⟨rows1, hrows1, h⟩ := bind_ok_inv h
      obtain ⟨at1, hat1, h⟩ := bind_ok_inv h
      have hat1v : at1.val = at_.val + 1 := add_ok at_ 1#usize at1 hat1
      obtain ⟨hcnt', hlow', hhi'⟩ := ih rows1 at1 (by omega) h
      cases o0 with
      | none =>
        have hback_eq : back0 none = rows := hRows.2.2.2 rows at_ back0 hmut0
        have hr1_eq : rows1 = rows := by
          have := ok_inj hrows1; rw [hback_eq] at this; exact this.symm
        subst hr1_eq
        refine ⟨hcnt', ?_, ?_⟩
        · intro i hi
          exact hlow' i (by omega)
        · intro i hi1 hi2 row' hrow'
          by_cases heq : i.val = at_.val
          · have hieq : i = at_ := UScalar.eq_of_val_eq heq
            subst hieq
            have h1 := hlow' i (by omega)
            rw [h1, hrow0] at hrow'
            cases ok_inj hrow'
          · exact hhi' i (by omega) hi2 row' hrow'
      | some row0 =>
        obtain ⟨row1, hres, hrows1⟩ := bind_ok_inv hrows1
        obtain rfl := ok_inj hrows1
        obtain ⟨hcnt1, hread1⟩ := hRows.2.1 rows at_ row0 back0 hmut0 row1
        refine ⟨hcnt'.trans hcnt1, ?_, ?_⟩
        · intro i hi
          rw [hlow' i (by omega), hread1 i]
          have hne : i ≠ at_ := fun heq => by subst heq; omega
          simp [hne]
        · intro i hi1 hi2 row' hrow'
          by_cases heq : i.val = at_.val
          · have hieq : i = at_ := UScalar.eq_of_val_eq heq
            subst hieq
            have h1 := hlow' i (by omega)
            rw [h1, hread1 i] at hrow'
            simp only [↓reduceIte] at hrow'
            obtain rfl := Option.some.inj (ok_inj hrow')
            exact ⟨row0, hrow0, hres⟩
          · have hne : i ≠ at_ := fun h0 => heq (congrArg UScalar.val h0)
            obtain ⟨r_mid, hmid, hres_mid⟩ := hhi' i (by omega) hi2 row' hrow'
            rw [hread1 i] at hmid
            simp only [hne, ↓reduceIte] at hmid
            exact ⟨r_mid, hmid, hres_mid⟩
    · rename_i hge
      have hgev : ¬ (at_.val < count.val) := hge
      obtain rfl := ok_inj h
      exact ⟨rfl, fun _ _ => rfl, fun _ _ _ _ _ => by omega⟩

theorem reset_rows_spec {B E R : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {rowsI : fictionet_core.layer.Rows R (conn.Conn B E)}
    (hRows : Machines.Storage.RowsLawful rowsI)
    {rows rows' : R} {count : Usize}
    (hcnt : rowsI.count rows = ok count)
    (h : memory.reset_rows bR bM eR eM rowsI rows = ok rows') :
    rowsI.count rows' = ok count ∧
    ∀ i : Usize, i.val < count.val →
      ∀ row' : conn.Conn B E, rowsI.row rows' i = ok (some row') →
        ∃ row, rowsI.row rows i = ok (some row) ∧
          conn.Conn.reset_closed_in_place bR bM eR eM row = ok row' := by
  unfold memory.reset_rows at h
  rw [hcnt, bind_ok] at h
  obtain ⟨hcnt', -, hhi'⟩ := reset_rows_loop_spec hRows rows rows' count 0#usize count.val (by simp) h
  exact ⟨hcnt'.trans hcnt, fun i hi row' hrow' => hhi' i (Nat.zero_le _) hi row' hrow'⟩

theorem saved_none_echo {saved : conn.TimeWaitSaved}
    (run : conn.TimeWaitSaved.NONE = ok saved) : EchoNegotiated saved.agreed saved.ecn := by
  unfold conn.TimeWaitSaved.NONE at run
  obtain ⟨_, _, run⟩ := TcpLayerScoreboard.bind_ok_inv run
  obtain ⟨_, _, run⟩ := TcpLayerScoreboard.bind_ok_inv run
  obtain rfl := (Result.ok_injective run).symm
  intro owed
  exact absurd owed (by simp [conn.EcnState.OFF])

theorem reopen_none_echo {reopen : conn.ReopenState}
    (run : conn.ReopenState.NONE = ok reopen) :
    SavedEcho reopen := by
  unfold conn.ReopenState.NONE at run
  obtain ⟨_, saved, run⟩ := TcpLayerScoreboard.bind_ok_inv run
  obtain rfl := (Result.ok_injective run).symm
  exact SavedEcho.inactive rfl

section
variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

theorem reset_closed_echo_row {c row : conn.Conn B E}
    (run : conn.Conn.reset_closed_in_place iR iM eR eM c = ok row) : EchoRow row := by
  unfold conn.Conn.reset_closed_in_place at run
  obtain ⟨_, _, run⟩ := TcpLayerScoreboard.bind_ok_inv run
  obtain ⟨_, _, run⟩ := TcpLayerScoreboard.bind_ok_inv run
  obtain ⟨_, _, run⟩ := TcpLayerScoreboard.bind_ok_inv run
  obtain ⟨_, _, run⟩ := TcpLayerScoreboard.bind_ok_inv run
  obtain ⟨_, _, run⟩ := TcpLayerScoreboard.bind_ok_inv run
  obtain ⟨_, clearSaved, run⟩ := TcpLayerScoreboard.bind_ok_inv run
  obtain ⟨_, _, run⟩ := TcpLayerScoreboard.bind_ok_inv run
  obtain rfl := (Result.ok_injective run).symm
  exact ⟨fun owed => absurd owed (by simp [conn.EcnState.OFF]), reopen_none_echo clearSaved⟩

end

/-- Successful host initialization clears both echo fields in every occupied row. -/
theorem tcp_new_rows_echo {M B E R O : Type} {mem : memory.Memory M B E R O}
    (rowLaw : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    {config : memory.Config} {arenas : memory.Arenas M B E R O} {key : Std.Array U8 32#usize}
    {s : Tcp M B E R O} (created : Tcp.new mem config arenas key = ok (some s)) :
    RowsEcho mem s := by
  unfold Tcp.new at created
  obtain ⟨_, _, created⟩ := TcpLayerScoreboard.bind_ok_inv created
  split at created
  · cases Result.ok_injective created
  · obtain ⟨_, _, created⟩ := TcpLayerScoreboard.bind_ok_inv created
    obtain ⟨_, count, created⟩ := TcpLayerScoreboard.bind_ok_inv created
    split at created
    · cases Result.ok_injective created
    · obtain ⟨_, _, created⟩ := TcpLayerScoreboard.bind_ok_inv created
      dsimp only at created
      split at created
      · cases Result.ok_injective created
      · obtain ⟨_, _, created⟩ := TcpLayerScoreboard.bind_ok_inv created
        split at created
        · obtain ⟨_, reset, created⟩ := TcpLayerScoreboard.bind_ok_inv created
          obtain rfl := (Option.some.inj (Result.ok_injective created)).symm
          obtain ⟨count', allReset⟩ := reset_rows_spec rowLaw count reset
          intro i row slot
          obtain ⟨_, slots, hidx, lookup⟩ := slot
          have same := Result.ok_injective (slots.symm.trans count')
          obtain ⟨_, _, resetRow⟩ := allReset i (same ▸ hidx) row lookup
          exact reset_closed_echo_row _ _ _ _ resetRow
        · cases Result.ok_injective created

/-! ## Main base-case theorem: `tcp_new_inv` -/

/-- For every configuration `config`, arenas `arenas`, and ISN key `key` accepted
by `Tcp.new`, under ONLY the four `StorageLaws` (`SliceLawful` × 3 + `RowsLawful`),
the constructed host `s₀` satisfies `TcpTopRel` on the empty log `[]` and empty
history `[]`. -/
theorem tcp_new_inv {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow)
    (hBuf : Machines.Storage.SliceLawful
      mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst)
    (hRuns : Machines.Storage.SliceLawful
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst)
    (hRows : Machines.Storage.RowsLawful
      mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (hOwed : Machines.Storage.SliceLawful
      mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst)
    (config : memory.Config) (arenas : memory.Arenas M Bf Rn Rw Ow)
    (key : Std.Array U8 32#usize) (s₀ : Tcp M Bf Rn Rw Ow)
    (start : Tcp.new mem config arenas key = ok (some s₀)) :
    TcpTopRel mem ⟨hBuf, hRuns, hRows, hOwed⟩ config key s₀ [] [] := by
  let laws : TcpStorageLaws mem := ⟨hBuf, hRuns, hRows, hOwed⟩
  let lwB := bufLaw laws
  let lwE := runsLaw laws
  let lwO := owedLaw laws
  have echoNegotiated := tcp_new_rows_echo hRows start
  unfold Tcp.new at start
  obtain ⟨mh, hmh, start⟩ := bind_ok_inv start
  have hmhv := max_half_spec hmh
  split at start
  · cases ok_inj start
  · obtain ⟨need, hneed, start⟩ := bind_ok_inv start
    obtain ⟨hneed_rows, hneed_rx, hneed_tx, hneed_runs, hneed_owed⟩ := layout_spec hneed
    obtain ⟨cnt, hcnt, start⟩ := bind_ok_inv start
    split at start
    · cases ok_inj start
    · rename_i hcnt_ge
      have hcnt_gev : need.rows.val ≤ cnt.val := by
        have : ¬ (cnt.val < need.rows.val) := hcnt_ge; omega
      obtain ⟨os, hos, start⟩ := bind_ok_inv start
      have hos_eq : os = lwO.view arenas.owed := by
        rw [lwO.as_ref] at hos; exact (ok_inj hos).symm
      subst hos_eq
      dsimp only at start
      split at start
      · cases ok_inj start
      · rename_i howed_ok
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at howed_ok
        have howed_pos : 0 < (lwO.view arenas.owed).length := by
          have hne0 : Slice.len (lwO.view arenas.owed) ≠ 0#usize := howed_ok.1.2
          have : (Slice.len (lwO.view arenas.owed)).val ≠ 0 := fun h0 =>
            hne0 (UScalar.eq_of_val_eq (by simpa using h0))
          rw [Slice.len_val] at this; omega
        have howed_le : (lwO.view arenas.owed).length ≤ Usize.max / 2 := by
          have hngt : ¬ (mh.val < (Slice.len (lwO.view arenas.owed)).val) := howed_ok.2
          rw [Slice.len_val, hmhv] at hngt; omega
        obtain ⟨bfit, hbfit, start⟩ := bind_ok_inv start
        split at start
        · rename_i hbfit_true
          subst hbfit_true
          obtain ⟨rows', hreset, start⟩ := bind_ok_inv start
          obtain rfl := Option.some.inj (ok_inj start)
          have hfit_all := buffers_fit_spec lwB lwE hcnt hbfit
          obtain ⟨hcnt', hreset_all⟩ := reset_rows_spec hRows hcnt hreset
          -- Extract per-row facts for every present slot of `s₀`.
          have hrow_facts : ∀ i row',
              SlotSome mem
                { rows := rows', owed := arenas.owed, owed_start := 0#usize,
                  owed_len := 0#usize, key := key, turn := 0#usize,
                  prepared := Prepared.Nothing, built := output.Built.NONE,
                  reports_owed := false, advice_owed := false,
                  deferred_mask := 0#u8, deferred_at := seq.FAR,
                  clock := 0#u64 }
                i row' →
              RingWf lwB row'.recv.buffer ∧
              RingWf lwB row'.send.buffer ∧
              config.receive_bytes.val ≤ (lwB.view row'.recv.buffer.storage).length ∧
              config.send_bytes.val ≤ (lwB.view row'.send.buffer.storage).length ∧
              config.runs.val ≤ (lwE.view row'.recv.early.rows).length ∧
              config.runs.val ≤ (lwE.view row'.sacked.rows).length ∧
              TcpLayerSackInv.SackBoardInv lwE row' ∧
              TcpLayerSackInv.RunsInv lwE row'.recv.early row'.recv.next.val
                (min row'.recv.edge.val
                  (row'.recv.next.val +
                    ((lwB.view row'.recv.buffer.storage).length - row'.recv.buffer.len.val))) ∧
              row'.state = conn.State.Closed ∧
              row'.owes = false ∧
              row'.cold_mask = 0#u8 ∧
              row'.now = 0#u64 ∧
              row'.ack_delay_ms = 0#u64 ∧
              row'.timers = conn.Timers.NONE ∧
              row'.reset = conn.Reset.None ∧
              row'.reports = conn.Reports.EMPTY ∧
              row'.challenge = conn.ChallengeLimit.DEFAULT ∧
              row'.keep_alive_ms = seq.FAR ∧
              row'.user_timeout_ms = seq.FAR ∧
              row'.idle = conn.Idle.Off ∧
              ColdMaskSound row' ∧
              tcpShiftFor (lwB.view row'.recv.buffer.storage).length = tcpShiftFor config.receive_bytes.val ∧
              row'.recv.edge.val - row'.recv.next.val ≤ 1073741824 ∧
              row'.keep_alive_at = seq.FAR ∧
              row'.user_timeout_at = seq.FAR ∧
              row'.reopen.tw_at_far = false ∧
              row'.keep_alive_owed = conn.KeepAlive.No ∧
              row'.rtt_config =
      { granularity := 1#u64, initial_rto := 1000#u64,
        minimum := 1000#u64, maximum := some 60000#u64 } ∧
              row'.retrans = conn.RetransLimits.DEFAULT := by
            intro i row' ⟨n, hn, hi_lt, hrow'⟩
            rw [hcnt'] at hn; obtain rfl := ok_inj hn
            obtain ⟨row0, hrow0, hres⟩ := hreset_all i hi_lt row' hrow'
            obtain ⟨hrx_ge, hrx_le, htx_ge, htx_le, he_ge, hs_ge, hsh_eq⟩ := hfit_all i hi_lt row0 hrow0
            obtain ⟨hst, howes, hcm, hnow, had, htim, hrst, hrep, hchal,
              hrx_st, hrx_s0, hrx_l0, htx_st, htx_s0, htx_l0,
              he_st, he_l0, hs_st, hs_l0, -, -, hrnext, hredge, hka, hut, hkaa, huta, htwf, hidle, hkao, hrm, hret, hcms⟩ :=
              reset_closed_in_place_spec _ _ _ _ row0 row' hres
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
              hst, howes, hcm, hnow, had, htim, hrst, hrep, hchal, hka, hut, hidle, hcms,
              by rw [hrx_st, ← hneed_rx]; exact hsh_eq,
              by rw [hrnext, hredge]; omega, hkaa, huta, htwf, hkao, hrm, hret⟩
            · -- RingWf recv
              refine ⟨by rw [hrx_st]; exact hrx_le, by rw [hrx_l0]; exact Nat.zero_le _,
                fun hp => by rw [hrx_s0]; exact hp, fun _ => ⟨by simp [hrx_s0], by simp [hrx_l0]⟩⟩
            · -- RingWf send
              refine ⟨by rw [htx_st]; exact htx_le, by rw [htx_l0]; exact Nat.zero_le _,
                fun hp => by rw [htx_s0]; exact hp, fun _ => ⟨by simp [htx_s0], by simp [htx_l0]⟩⟩
            · rw [hrx_st, ← hneed_rx]; exact hrx_ge
            · rw [htx_st, ← hneed_tx]; exact htx_ge
            · rw [he_st, ← hneed_runs]; exact he_ge
            · rw [hs_st, ← hneed_runs]; exact hs_ge
            · exact ⟨by rw [hs_l0]; exact Nat.zero_le _,
                by rw [hs_l0]; trivial,
                fun _ hx => by rw [hs_l0] at hx; simp [TcpLayerSackInv.boardOf] at hx⟩
            · exact ⟨by rw [he_l0]; exact Nat.zero_le _,
                by rw [he_l0]; trivial,
                fun _ hx => by rw [he_l0] at hx; simp [TcpLayerSackInv.boardOf] at hx⟩
          -- Assemble `TcpTopInv`!
          refine
            { kept := ⟨HostCalls.form_allowed_nil, rfl, rfl, .nil, .nil⟩
              clock_inv :=
                { key_eq := rfl
                  non_decreasing := .nil
                  clock_eq := rfl
                  host_time_le := fun _ hm => by simp [toHostLog] at hm
                  owed_cap_pos := howed_pos
                  owed_cap_ok := howed_le
                  owed_len_le := by simp
                  owed_start_lt := by simpa using howed_pos
                  turn_bound := fun n _ hpos => by simpa using hpos
                  deferred_clock := fun hne => absurd rfl hne
                  row_now_le := fun i row hslot => by
                    have hf := hrow_facts i row hslot
                    rw [hf.2.2.2.2.2.2.2.2.2.2.2.1] }
              host_queue :=
                { owed_match := ⟨OwedState.empty, rfl, rfl, fun _ hk => by simp at hk,
                    .nil, fun _ _ hm => by simp [OwedState.empty] at hm,
                    fun i row _ _ _ _ _ _ _ hslot hrst => by
                      have hr := (hrow_facts i row hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                      rw [hr] at hrst; cases hrst⟩
                  deferred_rows_sync := by
                    rintro ⟨i, row, hslot, hne, -⟩
                    exact absurd (hrow_facts i row hslot).2.2.2.2.2.2.2.2.1 hne
                  deferred_row_logged := fun i row hslot hne _ =>
                    absurd (hrow_facts i row hslot).2.2.2.2.2.2.2.2.1 hne
                  deferred_owed_imp := fun h => by simp [DEFERRED_OWED] at h
                  deferred_mask_bits := by
                    change (0#u8 &&& ~~~(DEFERRED_ROWS ||| DEFERRED_OWED)) = 0#u8
                    unfold DEFERRED_ROWS DEFERRED_OWED; decide
                  deferred_at_far := fun _ => rfl
                  reports_owed_sound := fun _ i row hslot => by
                    rw [(hrow_facts i row hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
                    simp [conn.Reports.EMPTY]
                  advice_owed_sound := fun _ i row hslot => by
                    rw [(hrow_facts i row hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
                    simp [conn.RetransLimits.DEFAULT]
                  pending_reports_match := ⟨[], rfl, List.nodup_nil,
                    fun i row hslot => by
                      have hrep := (hrow_facts i row hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                      simp [rowPendingReports, hrep, conn.Reports.EMPTY, conn.IcmpReport.NONE],
                    fun _ _ => ⟨fun hm => by simp at hm, fun ⟨i, row, hslot, _, hr⟩ => by
                      have hrep := (hrow_facts i row hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                      simp [rowPendingReports, hrep, conn.Reports.EMPTY, conn.IcmpReport.NONE] at hr⟩⟩ }
              witness := ⟨fun _ => [], ?_, ?_, ?_, ?_⟩
              no_wire_close := NoWireClose.nil }
          · -- HostReads [] (fun _ => [])
            refine ⟨fun _ hm => by simp [toHostLog, names] at hm, ?_⟩
            refine ⟨fun _ _ hi => by simp [toHostLog] at hi,
              ⟨fun _ _ _ hi => by simp [toHostLog] at hi,
               fun _ _ _ _ hi => by simp [toHostLog] at hi⟩,
              fun _ _ _ _ _ hm => by simp [recordAt, stateOf, current] at hm,
              fun _ _ _ _ _ _ _ _ hi => by simp [toHostLog] at hi,
              fun _ _ _ _ _ _ hm => by simp [recordAt, stateOf, current] at hm,
              fun _ hm => by simp [toHostLog, names] at hm,
              .nil⟩
          · -- RowsInv
            refine
              { count_ok := ⟨cnt, hcnt', by rw [← hneed_rows]; exact hcnt_gev⟩
                gen_mono := fun _ _ _ _ hm => by simp [toHostLog, names] at hm
                cold_mask_sound := fun i row hslot =>
                  (hrow_facts i row hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                live_no_reset := fun i row hslot _ =>
                  (hrow_facts i row hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                live_no_close_report := fun i row hslot hne =>
                  absurd (hrow_facts i row hslot).2.2.2.2.2.2.2.2.1 hne
                est_fin_none := fun i row hslot established => by
                  rw [(hrow_facts i row hslot).2.2.2.2.2.2.2.2.1] at established
                  cases established
                echo_negotiated := echoNegotiated
                rx_shift_eq := fun i row hslot =>
                  (hrow_facts i row hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                retrans_limits_wf := fun i row hslot => by
                  rw [(hrow_facts i row hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
                  unfold conn.RetransLimits.DEFAULT conn.DEFAULT_R1_MS conn.DEFAULT_R2_MS conn.MIN_R2_SYN_MS
                  refine ⟨rfl, rfl, Or.inr (by decide)⟩
                syn_una_iss_sync := fun i row hslot hft => by
                  have hst := (hrow_facts i row hslot).2.2.2.2.2.2.2.2.1
                  rw [hst] at hft; exact False.elim hft
                ts_offset_sync := fun i row hslot hft => by
                  have hst := (hrow_facts i row hslot).2.2.2.2.2.2.2.2.1
                  rw [hst] at hft; exact False.elim hft
                receive_shift_sync := fun i row hslot hft => by
                  have hst := (hrow_facts i row hslot).2.2.2.2.2.2.2.2.1
                  rw [hst] at hft; exact False.elim hft
                pre_sync_clean := fun i row hslot => by
                  have hst := (hrow_facts i row hslot).2.2.2.2.2.2.2.2.1
                  have hedge := (hrow_facts i row hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                  simp [hst, hedge]
                send_max_le_buf := fun i row hslot hft => by
                  have hst := (hrow_facts i row hslot).2.2.2.2.2.2.2.2.1
                  rw [hst] at hft; exact False.elim hft
                reopen_no_syn_data := fun _ hm => by simp [toHostLog, names] at hm
                listen_start_clean := fun _ hm => by simp [toHostLog, names] at hm
                all_syns_ws := fun _ hm => by simp [toHostLog, names] at hm
                slot_wf := fun i row hslot => by
                  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, hst, howes, hcm, _, had, htim, hrst, _, hchal, hka, hut, hidle, _, _, _⟩ :=
                    hrow_facts i row hslot
                  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, ?_, ?_, Or.inl hka, Or.inl hut, by simp [hidle, hka, hut], ?_, ?_, ?_⟩
                  · rw [had]; decide
                  · rw [hchal]; unfold conn.ChallengeLimit.DEFAULT conn.DEFAULT_CHALLENGE_LIMIT; decide
                  · intro _
                    refine ⟨by rw [howes, hrst],
                      by rw [htim]; simp [conn.Timers.NONE],
                      by rw [hcm]; simp [conn.COLD_DEFERRED]⟩
                  · intro hlis; rw [hst] at hlis; cases hlis
                  · intro hft; rw [hst] at hft; exact False.elim hft
                closed_inc_ended := fun _ hm => by simp [toHostLog, names] at hm
                unique_tcb := fun _ _ r1 _ _ hs1 _ hft1 => by
                  have hst := (hrow_facts _ r1 hs1).2.2.2.2.2.2.2.2.1
                  rw [hst] at hft1; exact False.elim hft1
                unique_listen := fun _ _ r1 _ _ hs1 _ hlis1 => by
                  have hst := (hrow_facts _ r1 hs1).2.2.2.2.2.2.2.2.1
                  rw [hst] at hlis1; cases hlis1
                reopen_saved_sync := fun i row _ hact =>
                  absurd (hrow_facts i row hact.1).2.2.2.2.2.2.2.2.1 hact.2.1 }
          · -- NotBeforeInv
            refine
              { rto_floor := fun i row _ hact =>
                  absurd (hrow_facts i row hact.1).2.2.2.2.2.2.2.2.1 hact.2.1
                persist_floor := fun i row _ hact =>
                  absurd (hrow_facts i row hact.1).2.2.2.2.2.2.2.2.1 hact.2.1
                persist_at_una := fun i row _ hact =>
                  absurd (hrow_facts i row hact.1).2.2.2.2.2.2.2.2.1 hact.2.1
                time_wait_exact := fun i row _ hact =>
                  absurd (hrow_facts i row hact.1).2.2.2.2.2.2.2.2.1 hact.2.1
                time_wait_only := fun i row hslot _ => by
                  have htim := (hrow_facts i row hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.1
                  have htwf := (hrow_facts i row hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                  exact ⟨by rw [htim]; simp [conn.Timers.NONE], htwf⟩
                user_timeout_valid := fun i row hslot hne => by
                  have huta := (hrow_facts i row hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                  exact absurd huta hne
                idle_positive_and_eligible := fun i row hslot hne => by
                  have htim := (hrow_facts i row hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.1
                  rw [htim] at hne; simp [conn.Timers.NONE] at hne
                idle_deadlines_exact := fun i row hslot => by
                  have htim := (hrow_facts i row hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.1
                  have hidle := (hrow_facts i row hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                  have hkaa := (hrow_facts i row hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                  have huta := (hrow_facts i row hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                  have hkao := (hrow_facts i row hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                  refine ⟨by rw [htim, hkaa, huta]; simp [conn.Timers.NONE],
                    fun _ => hkao, fun _ => ⟨hkaa, huta, hkao⟩, fun hon => by rw [hidle] at hon; cases hon⟩
                rtt_min_floor := fun i row hslot => by
                  have hrc := (hrow_facts i row hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                  exact ⟨by rw [hrc]; decide, hrc⟩
                timers_wake_eq := fun i row hslot => by
                  have htim := (hrow_facts i row hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.1
                  rw [htim]; simp [conn.Timers.NONE] }
          · -- DueInv
            refine
              { owed_conn_replies := fun i row _ hact =>
                  absurd (hrow_facts i row hact.1).2.2.2.2.2.2.2.2.1 hact.2.1
                active_open_syn_due := fun i row _ hact =>
                  absurd (hrow_facts i row hact.1).2.2.2.2.2.2.2.2.1 hact.2.1
                ack_deadline_armed := fun i row _ _ _ hact =>
                  absurd (hrow_facts i row hact.1).2.2.2.2.2.2.2.2.1 hact.2.1
                unacked_rto_armed := fun i row _ _ hact =>
                  absurd (hrow_facts i row hact.1).2.2.2.2.2.2.2.2.1 hact.2.1
                zwp_armed := fun i row _ _ hact =>
                  absurd (hrow_facts i row hact.1).2.2.2.2.2.2.2.2.1 hact.2.1
                fin_queued_progress := fun i row _ hact =>
                  absurd (hrow_facts i row hact.1).2.2.2.2.2.2.2.2.1 hact.2.1
                fin_queued_ready := fun i row _ hact =>
                  absurd (hrow_facts i row hact.1).2.2.2.2.2.2.2.2.1 hact.2.1
                unsent_progress := fun i row _ hact =>
                  absurd (hrow_facts i row hact.1).2.2.2.2.2.2.2.2.1 hact.2.1
                pending_reset_tracked := fun i row hslot hne => by
                  have hrst := (hrow_facts i row hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                  exact absurd hrst hne
                pending_report_pullable := fun i row _ hact =>
                  absurd (hrow_facts i row hact.1).2.2.2.2.2.2.2.2.1 hact.2.1 }
        · cases ok_inj start

/-! ## Check B2 closed witness: `tcp_starts_net_default` -/

section NetDefaultWitness

/-- Concrete 1-row TCP memory dictionary matching `net`'s default 8192-byte
socket buffers, 8-run tables, and 4 owed-reset slots. -/
def defaultBufSlice : Slice U8 :=
  Slice.from (List.replicate 8192 0#u8) (by rw [List.length_replicate]; scalar_tac)

def defaultRunSlice : Slice assemble.Run :=
  Slice.from (List.replicate 8 assemble.Run.EMPTY) (by rw [List.length_replicate]; scalar_tac)

def defaultOwedSlice : Slice Owed :=
  Slice.from (List.replicate 4 NO_RESET) (by rw [List.length_replicate]; scalar_tac)

def defaultRowsInst :
    fictionet_core.layer.Rows (Option (conn.Conn (Slice U8) (Slice assemble.Run)))
      (conn.Conn (Slice U8) (Slice assemble.Run)) where
  count := fun _ => ok 1#usize
  row := fun r i => ok (if i = 0#usize then r else none)
  row_mut := fun r i => ok (if i = 0#usize then r else none, fun o => if i = 0#usize then o else r)

def defaultMem :
    memory.Memory Unit (Slice U8) (Slice assemble.Run)
      (Option (conn.Conn (Slice U8) (Slice assemble.Run))) (Slice Owed) where
  coreconvertAsRefSelf_BufferSliceU8Inst := ⟨fun x => ok x⟩
  coreconvertAsMutSelf_BufferSliceU8Inst := ⟨fun x => ok (x, fun y => y)⟩
  coreconvertAsRefSelf_RunsSliceRunInst := ⟨fun x => ok x⟩
  coreconvertAsMutSelf_RunsSliceRunInst := ⟨fun x => ok (x, fun y => y)⟩
  fictionet_corelayerRowsSelf_RowsConnInst := defaultRowsInst
  coreconvertAsRefSelf_OwedSliceOwedInst := ⟨fun x => ok x⟩
  coreconvertAsMutSelf_OwedSliceOwedInst := ⟨fun x => ok (x, fun y => y)⟩

/-- `net`'s real default TCP configuration (1 connection, 8192-byte RX/TX
buffers, 8 runs per table, 4 owed-reset places). -/
def defaultConfig : memory.Config :=
  { connections := 1#usize
    receive_bytes := 8192#usize
    send_bytes := 8192#usize
    runs := 8#usize
    resets := 4#usize }

def defaultKey : Std.Array U8 32#usize :=
  Std.Array.repeat 32#usize 0#u8

/-- Default `Arenas` on `defaultMem`. -/
def defaultArenasEmpty :
    memory.Arenas Unit (Slice U8) (Slice assemble.Run)
      (Option (conn.Conn (Slice U8) (Slice assemble.Run))) (Slice Owed) :=
  { rows := none, owed := defaultOwedSlice }

private theorem sat_mul_usize_exists (a b : Usize) :
    ∃ p, memory.sat_mul_usize a b = ok p := by
  unfold memory.sat_mul_usize
  by_cases hz : ((a = 0#usize) || (b = 0#usize)) = true
  · exact ⟨0#usize, by simp [hz]⟩
  · simp only [hz, ↓reduceIte]
    have hbpos : 0 < b.val := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hz
      have : b.val ≠ 0 := fun h0 => hz.2 (UScalar.eq_of_val_eq (by simpa using h0))
      omega
    obtain ⟨q, hq, hqv⟩ := UScalar.div_spec (x := core.num.Usize.MAX) (y := b) (by omega)
    rw [hq, bind_ok]
    by_cases hgt : a > q
    · exact ⟨core.num.Usize.MAX, by simp [hgt]⟩
    · have hle : a.val * b.val ≤ UScalar.max .Usize := by
        have haq : a.val ≤ q.val := by have : ¬ (q.val < a.val) := hgt; omega
        have hqb : q.val * b.val ≤ core.num.Usize.MAX.val := by
          rw [hqv]; exact Nat.div_mul_le_self _ _
        have hab : a.val * b.val ≤ q.val * b.val := Nat.mul_le_mul_right b.val haq
        have hmax : core.num.Usize.MAX.val = UScalar.max .Usize := by scalar_tac
        omega
      obtain ⟨p, hp, _⟩ := TcpLayerScoreboard.ok_of_spec (UScalar.mul_spec (x := a) (y := b) hle)
      exact ⟨p, by simp [hgt, hp]⟩

/-- Check B2 witness: `Tcp.new` accepts `defaultConfig` on a closed
configuration with zero free variables, proved on the foundations. -/
theorem tcp_starts_net_default :
    ∃ s, Tcp.new defaultMem defaultConfig defaultArenasEmpty defaultKey = ok (some s) := by
  unfold Tcp.new defaultConfig defaultArenasEmpty defaultMem
  have hmh : ∃ m : Usize, memory.MAX_HALF = ok m ∧ 8192 ≤ m.val := by
    unfold memory.MAX_HALF
    obtain ⟨m, hm, hmv⟩ := UScalar.div_spec (x := core.num.Usize.MAX) (y := 2#usize) (by decide)
    refine ⟨m, hm, ?_⟩
    have hmax : 8192 * 2 ≤ (core.num.Usize.MAX : Usize).val := by
      simp [core.num.Usize.MAX]; scalar_tac
    have h2 : (2#usize).val = 2 := by decide
    rw [h2] at hmv
    omega
  obtain ⟨m, hm, hmge⟩ := hmh
  rw [hm, bind_ok]
  have h8192 : (8192#usize).val = 8192 := by decide
  have h4 : (4#usize).val = 4 := by decide
  have hcond1 : ((8192#usize > m) || (8192#usize > m)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    exact ⟨fun h => by have : m.val < (8192#usize).val := h; omega,
           fun h => by have : m.val < (8192#usize).val := h; omega⟩
  simp only [hcond1, Bool.false_eq_true, ↓reduceIte]
  have hlay : ∃ lay, memory.layout
      { connections := 1#usize, receive_bytes := 8192#usize, send_bytes := 8192#usize, runs := 8#usize, resets := 4#usize } = ok lay ∧
      lay.rows = 1#usize ∧ lay.owed = 4#usize := by
    unfold memory.layout
    obtain ⟨p1, hp1⟩ := sat_mul_usize_exists 1#usize (core.num.Usize.saturating_add 8192#usize 8192#usize)
    obtain ⟨p2, hp2⟩ := sat_mul_usize_exists 1#usize 2#usize
    obtain ⟨p3, hp3⟩ := sat_mul_usize_exists p2 8#usize
    refine ⟨{ rows := 1#usize, receive_bytes := 8192#usize, send_bytes := 8192#usize,
              runs := 8#usize, owed := 4#usize, buffer_bytes := p1, run_places := p3 }, ?_, rfl, rfl⟩
    simp only [lift, bind_ok, hp1, hp2, hp3]
  obtain ⟨lay, hlay, hlay_rows, hlay_owed⟩ := hlay
  rw [hlay, bind_ok, hlay_rows, hlay_owed]
  have hcnt : defaultRowsInst.count none = ok 1#usize := rfl
  rw [hcnt, bind_ok]
  have hcnt_ok : ¬ ((1#usize : Usize) < 1#usize) := by decide
  simp only [hcnt_ok, ↓reduceIte, bind_ok]
  have holen : Slice.len defaultOwedSlice = 4#usize := by
    apply UScalar.eq_of_val_eq
    rw [Slice.len_val]
    simp [defaultOwedSlice, Slice.length]
  have howed_ok : (((4#usize < 4#usize) || (4#usize = 0#usize)) || (4#usize > m)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    exact ⟨⟨by decide, by decide⟩, fun h => by have : m.val < (4#usize).val := h; omega⟩
  simp only [holen, howed_ok, Bool.false_eq_true, ↓reduceIte]
  have h01 : (0#usize : Usize) + 1#usize = ok 1#usize := by
    obtain ⟨r, hr, hrv⟩ := TcpLayerScoreboard.ok_of_spec
      (UScalar.add_spec (x := 0#usize) (y := 1#usize) (by scalar_tac))
    have : r = 1#usize := UScalar.eq_of_val_eq (by simpa using hrv)
    exact hr.trans (congrArg ok this)
  have hbf : memory.buffers_fit
      ⟨fun x => ok x⟩ ⟨fun x => ok (x, fun y => y)⟩
      ⟨fun x => ok x⟩ ⟨fun x => ok (x, fun y => y)⟩
      defaultRowsInst none lay = ok true := by
    unfold memory.buffers_fit memory.buffers_fit_loop
    have hc : defaultRowsInst.count none = ok 1#usize := rfl
    have hr : defaultRowsInst.row none 0#usize = ok none := rfl
    rw [hc, bind_ok]
    simp only [show (0#usize < 1#usize) by decide, ↓reduceIte, hr, bind_ok, h01]
    unfold memory.buffers_fit_loop
    simp [show ¬ (1#usize < 1#usize) by decide]
  have hrr : memory.reset_rows
      ⟨fun x => ok x⟩ ⟨fun x => ok (x, fun y => y)⟩
      ⟨fun x => ok x⟩ ⟨fun x => ok (x, fun y => y)⟩
      defaultRowsInst none = ok none := by
    unfold memory.reset_rows memory.reset_rows_loop
    have hc : defaultRowsInst.count none = ok 1#usize := rfl
    have hrm : defaultRowsInst.row_mut none 0#usize = ok (none, fun o => o) := by
      simp [defaultRowsInst]
    rw [hc, bind_ok]
    simp only [show (0#usize < 1#usize) by decide, ↓reduceIte, hrm, bind_ok, h01]
    unfold memory.reset_rows_loop
    simp [show ¬ (1#usize < 1#usize) by decide]
  rw [hbf, bind_ok]
  simp only [↓reduceIte, hrr, bind_ok]
  exact ⟨_, rfl⟩

end NetDefaultWitness

#print axioms tcp_new_inv
#print axioms tcp_starts_net_default

end TcpLayerTopStart
