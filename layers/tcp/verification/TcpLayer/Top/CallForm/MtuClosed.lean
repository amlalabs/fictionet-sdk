import TcpLayer.Top.CallForm.CookieClosedRows
import TcpLayer.Top.CallForm.OwedEncodes
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Effect.Tcp.TakeWithMtu
import TcpLayer.Effect.Tcp.TakeWithCe
import TcpLayer.Top.CallForm.ReportClosed

/-! # The device MTU on a host whose rows are all CLOSED

The device MTU reaches the general receive path only through the cookie
SYN,ACK's MSS (`cookie_overflow`), a confirmed cookie's seating, a TIME-WAIT
handoff and a listener's reset test. On a host whose rows are all CLOSED no
row matches a segment (`find_for_closed`) and no listener answers a cookie
(`cookie_overflow_closed`), so the general path at any device MTU is the one
at zero (`take_general_with_mtu_closed`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTop

variable {M Bf Rn Rw Ow : Type}

theorem take_general_looked_mtu_closed {mem : memory.Memory M Bf Rn Rw Ow}
    (hRows : RowsLaw mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s : Tcp M Bf Rn Rw Ow) (n : Usize)
    (hcl : ClosedRows mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst n s.rows)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (ce : Bool)
    (now : U64) (mtu : U32) :
    Tcp.take_general_looked mem s net bytes syns ce now mtu .Unlooked =
      Tcp.take_general_looked mem s net bytes syns ce now 0#u32 .Unlooked := by
  unfold Tcp.take_general_looked
  simp only [find_for_closed hRows s n hcl, cookie_overflow_closed hRows s n hcl, bind_ok]

theorem take_general_with_mtu_closed {mem : memory.Memory M Bf Rn Rw Ow}
    (hRows : RowsLaw mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s : Tcp M Bf Rn Rw Ow) (n : Usize)
    (hcl : ClosedRows mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst n s.rows)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (ce : Bool)
    (now : U64) (mtu : U32) :
    Tcp.take_general_with_mtu mem s net bytes syns ce now mtu =
      Tcp.take_general mem s net bytes syns ce now := by
  have rows : (TcpLayerStepClock.stepped s now).rows = s.rows := by
    unfold TcpLayerStepClock.stepped; split <;> rfl
  have hcl' : ClosedRows mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst n
      (TcpLayerStepClock.stepped s now).rows := rows ▸ hcl
  unfold Tcp.take_general Tcp.take_general_with_mtu
  rw [TcpLayerStepClock.step_clock_eq, bind_ok, bind_ok]
  exact take_general_looked_mtu_closed hRows _ n hcl' net bytes syns ce _ mtu

/-- `owe_with_ts` neither reads nor writes the stashed cookie MTU. -/
theorem owe_with_ts_cookie_ack_mtu {mem : memory.Memory M Bf Rn Rw Ow}
    (s : Tcp M Bf Rn Rw Ow) (m : U32) (ends : conn.Ends) (reply : arrive.Reply) (tos : U8)
    (hop : Option U8) (present : Bool) (val ecr : U32) :
    Tcp.owe_with_ts mem { s with cookie_ack_mtu := m } ends reply tos hop present val ecr =
      (do let r ← Tcp.owe_with_ts mem s ends reply tos hop present val ecr
          ok { r with cookie_ack_mtu := m }) := by
  unfold Tcp.owe_with_ts Tcp.queue_owed
  cases reply <;> simp only [bind_ok, ↓reduceIte, Bool.false_eq_true] <;>
    (try rfl) <;>
    (cases mem.coreconvertAsMutSelf_OwedSliceOwedInst.as_mut s.owed using Aeneas.Std.Result.casesOn with
     | ok p => (obtain ⟨places, back⟩ := p; simp only [bind_ok, uncurry_apply_pair]; split <;>
          (try rfl) <;> (simp only [bind_assoc]; rfl))
     | fail _ => rfl
     | div => rfl)

/-- On a host whose rows are all CLOSED, the general path started with a
different stashed cookie MTU ends with that one, and otherwise as it would. -/
theorem take_general_looked_cookie_ack_mtu_closed {mem : memory.Memory M Bf Rn Rw Ow}
    (hRows : RowsLaw mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s : Tcp M Bf Rn Rw Ow) (n : Usize)
    (hcl : ClosedRows mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst n s.rows)
    (m : U32) (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns)
    (ce : Bool) (now : U64) :
    Tcp.take_general_looked mem { s with cookie_ack_mtu := m } net bytes syns ce now 0#u32 .Unlooked =
      (do let (a, r) ← Tcp.take_general_looked mem s net bytes syns ce now 0#u32 .Unlooked
          ok (a, { r with cookie_ack_mtu := m })) := by
  have hcl' : ClosedRows mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst n
      ({ s with cookie_ack_mtu := m } : Tcp M Bf Rn Rw Ow).rows := hcl
  unfold Tcp.take_general_looked
  simp only [find_for_closed hRows s n hcl, find_for_closed hRows _ n hcl',
    cookie_overflow_closed hRows s n hcl, cookie_overflow_closed hRows _ n hcl', bind_ok,
    uncurry_apply_pair]
  cases fictionet_proto_tcp.segment.decode_received net bytes using Aeneas.Std.Result.casesOn with
  | fail _ => rfl
  | div => rfl
  | ok r =>
    cases r with
    | Err _ => rfl
    | Ok decoded =>
      simp only [bind_ok]
      cases arrive.seg_of decoded (Slice.len bytes) using Aeneas.Std.Result.casesOn with
      | fail _ => rfl
      | div => rfl
      | ok sg =>
        simp only [bind_ok]
        cases syn_ignored sg.flags syns net using Aeneas.Std.Result.casesOn with
        | fail _ => rfl
        | div => rfl
        | ok b =>
          simp only [bind_ok]
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases hst : sg.stamps <;> simp only [bind_ok, uncurry_apply_pair] <;>
              (cases mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s.owed using Aeneas.Std.Result.casesOn with
               | fail _ => rfl
               | div => rfl
               | ok places =>
                 simp only [bind_ok]
                 split
                 · rfl
                 · cases ends_of net decoded.fields.source_port decoded.fields.destination_port using Aeneas.Std.Result.casesOn with
                   | fail _ => rfl
                   | div => rfl
                   | ok ends =>
                     simp only [bind_ok]
                     cases arrive.reset_for _ using Aeneas.Std.Result.casesOn with
                     | fail _ => rfl
                     | div => rfl
                     | ok rr =>
                       simp only [bind_ok, owe_with_ts_cookie_ack_mtu]
                       cases Tcp.owe_with_ts mem s ends rr 0#u8 none _ 0#u32 _ using Aeneas.Std.Result.casesOn <;> rfl)
          · rfl

theorem take_general_cookie_ack_mtu_closed {mem : memory.Memory M Bf Rn Rw Ow}
    (hRows : RowsLaw mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s : Tcp M Bf Rn Rw Ow) (n : Usize)
    (hcl : ClosedRows mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst n s.rows)
    (m : U32) (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns)
    (ce : Bool) (now : U64) :
    Tcp.take_general mem { s with cookie_ack_mtu := m } net bytes syns ce now =
      (do let (a, r) ← Tcp.take_general mem s net bytes syns ce now
          ok (a, { r with cookie_ack_mtu := m })) := by
  have rows : (TcpLayerStepClock.stepped s now).rows = s.rows := by
    unfold TcpLayerStepClock.stepped; split <;> rfl
  have hcl' : ClosedRows mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst n
      (TcpLayerStepClock.stepped s now).rows := rows ▸ hcl
  have stepped : TcpLayerStepClock.stepped ({ s with cookie_ack_mtu := m } : Tcp M Bf Rn Rw Ow) now =
      ({ TcpLayerStepClock.stepped s now with cookie_ack_mtu := m } : Tcp M Bf Rn Rw Ow) := by
    unfold TcpLayerStepClock.stepped; split <;> rfl
  have eff : TcpLayerStepClock.effNow ({ s with cookie_ack_mtu := m } : Tcp M Bf Rn Rw Ow) now =
      TcpLayerStepClock.effNow s now := rfl
  unfold Tcp.take_general Tcp.take_general_with_mtu
  rw [TcpLayerStepClock.step_clock_eq, TcpLayerStepClock.step_clock_eq, bind_ok, bind_ok, bind_ok,
    stepped, eff]
  exact take_general_looked_cookie_ack_mtu_closed hRows _ n hcl' m net bytes syns ce _

/-- On a host whose rows are all CLOSED, taking a segment at any device MTU
ends as `take_with_ce` would, but for the stashed cookie MTU. -/
theorem take_with_mtu_closed {mem : memory.Memory M Bf Rn Rw Ow}
    (hRows : RowsLaw mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s : Tcp M Bf Rn Rw Ow) (n : Usize)
    (hcl : ClosedRows mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst n s.rows)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (ce : Bool)
    (now : U64) (mtu : U32) {r : Arrived} {s' : Tcp M Bf Rn Rw Ow}
    (taken : Tcp.take_with_ce mem s net bytes syns ce now = ok (r, s')) :
    ∃ r' c, Tcp.take_with_mtu mem s net bytes syns ce now mtu =
      ok (r', { s' with cookie_ack_mtu := c }) := by
  have general : Tcp.take_general mem s net bytes syns ce now = ok (r, s') :=
    (take_with_ce_falls_to_general hRows s n hcl net bytes syns ce now).symm.trans taken
  have eta : ({ s' with cookie_ack_mtu := s'.cookie_ack_mtu } : Tcp M Bf Rn Rw Ow) = s' := rfl
  rw [TcpEffect.Tcp.take_with_mtu_eq]
  by_cases zero : mtu = 0#u32
  · exact ⟨r, s'.cookie_ack_mtu, by simp only [zero, ↓reduceIte, eta, taken]⟩
  simp only [zero, ↓reduceIte]
  have viaGeneral : Tcp.take_general_with_mtu mem s net bytes syns ce now mtu = ok (r, s') := by
    rw [take_general_with_mtu_closed hRows s n hcl]; exact general
  split
  · rename_i long
    have h20 : 20 ≤ bytes.length := by
      have v : 20 ≤ (Slice.len bytes).val := long
      rwa [Slice.len_val] at v
    obtain ⟨i, hi, -⟩ := TcpLayerAcceptable.ok_of_spec
      (Slice.index_usize_spec bytes 13#usize (by simp [Slice.length] at h20 ⊢; omega))
    simp only [hi, bind_ok, lift]
    split
    · split
      · exact ⟨r, s'.cookie_ack_mtu, by rw [eta]; exact taken⟩
      · rw [TcpEffect.Tcp.take_cookie_ack_eq]
        simp only [zero, ↓reduceIte, hi, bind_ok, lift]
        split
        · exact ⟨r, s'.cookie_ack_mtu, by rw [eta]; exact taken⟩
        · split
          · exact ⟨r, s'.cookie_ack_mtu, by rw [eta]; exact viaGeneral⟩
          · rename_i noCe
            have cfalse : ce = false := by simpa using noCe
            subst cfalse
            have falls := take_falls_to_general hRows { s with cookie_ack_mtu := mtu } n hcl net
              bytes syns now
            have plain : Tcp.take_general mem s net bytes syns false now = ok (r, s') := general
            rw [falls, take_general_cookie_ack_mtu_closed hRows s n hcl, plain]
            exact ⟨r, 0#u32, by simp⟩
    · exact ⟨r, s'.cookie_ack_mtu, by rw [eta]; exact viaGeneral⟩
  · exact ⟨r, s'.cookie_ack_mtu, by rw [eta]; exact viaGeneral⟩

end TcpLayerTop
