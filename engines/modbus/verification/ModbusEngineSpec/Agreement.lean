import ModbusEngineSpec.Deadlock
import TcpEngineSpec

/-! # Modbus boundaries

The TCP engine uses `UInt8`; Modbus uses the shared wire prelude's `U8`.
The conversions below preserve every byte in both directions. A write
that fits TCP's send buffer queues precisely the Modbus bytes. Reads
handle every framed ADU, including malformed request and response PDUs.
Application demands use `Demand`, and backend and confirmation drains use
the same types stored by the engine [TCP 3.1.2-3.1.3, 4.3.2, 4.4].
-/

namespace Spec.Agreement

open Spec.Interface Modbus.Interface

def toTcp (bs : Bytes) : List UInt8 := bs.map (fun b => UInt8.ofNat b.val)

def fromTcp (bs : List UInt8) : Bytes := bs.map (fun b => Wire.byte b.toNat)

@[simp] theorem fromTcp_toTcp (bs : Bytes) : fromTcp (toTcp bs) = bs := by
  simp only [toTcp, fromTcp, List.map_map]
  conv_rhs => rw [← List.map_id bs]
  apply List.map_congr_left
  intro b _
  simp only [Function.comp_apply, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (Wire.val_lt b)]
  exact Wire.byte_val_self b

@[simp] theorem toTcp_fromTcp (bs : List UInt8) : toTcp (fromTcp bs) = bs := by
  simp only [toTcp, fromTcp, List.map_map]
  conv_rhs => rw [← List.map_id bs]
  apply List.map_congr_left
  intro b _
  simp only [Function.comp_apply, Wire.byte_val, Nat.mod_eq_of_lt b.toNat_lt]
  exact UInt8.ofNat_toNat

@[simp] theorem toTcp_length (bs : Bytes) : (toTcp bs).length = bs.length :=
  List.length_map _

@[simp] theorem fromTcp_length (bs : List UInt8) : (fromTcp bs).length = bs.length :=
  List.length_map _

/-- TCP accepts a complete Modbus write whenever it is writable and the
bytes fit. No byte is split or changed by the boundary [TCP 3.1.2, 4.3.2]. -/
theorem tcp_write_accepts (t : TcpSpec.Tcb) (choice : TcpSpec.Choice) (bs : Bytes) (backing : Nat)
    (nonempty : bs ≠ []) (writable : TcpSpec.writable t.state)
    (notClosing : t.closeQueued = false)
    (fits : t.unsent.length + (t.sndNext - t.sndUna).toNat + bs.length ≤ t.sendCapacity) :
    (TcpSpec.stepCore t choice (.write ⟨toTcp bs, backing⟩ false)).1.unsent = t.unsent ++ toTcp bs ∧
    (TcpSpec.stepCore t choice (.write ⟨toTcp bs, backing⟩ false)).2.1 = [] := by
  have ne : toTcp bs ≠ [] := by
    intro h
    apply nonempty
    calc
      bs = fromTcp (toTcp bs) := (fromTcp_toTcp bs).symm
      _ = fromTcp [] := congrArg fromTcp h
      _ = [] := rfl
  have state : ¬(t.state = .listen ∨ t.state = .pending) := by
    cases h : t.state <;> simp_all [TcpSpec.writable]
  simp [TcpSpec.stepCore, state, writable, notClosing, ne, fits]

/-- Every serialization permitted by the engine is a protocol ADU,
with exactly the original payload and no trailing bytes. -/
theorem output_refines_protocol {σ : Type} {c : Config} {e : Engine σ}
    (h : EngineObligations c e) {out : TcpOutput} {bs : Bytes}
    (encoded : e.encode out = some bs) :
    ∃ a : Modbus.Adu, a.WellFormed ∧ OutboundPdu out a.pdu ∧
      Modbus.decodeFrame bs = .adu a [] ∧ readStream bs = ([a], .needMore []) := by
  obtain ⟨pdu, hpdu, hwf, rfl⟩ := h.encodeSound out bs encoded
  have pdu_eq : (out.adu pdu).pdu = pdu := by cases out <;> rfl
  refine ⟨out.adu pdu, hwf, by simpa only [pdu_eq] using hpdu, ?_, ?_⟩
  · simpa using decodeFrame_encodeAdu (out.adu pdu) [] hwf
  · simpa [readStream] using readStream_encodeAdu (out.adu pdu) [] hwf

/-- The wire input boundary is total for both roles whenever admission
has room. The address-error obligation is discharged inside the theorem. -/
theorem input_agreement {σ : Type} {c : Config} {e : Engine σ}
    (h : EngineObligations c e) (role : Role) (conn : Nat) (s : σ)
    {a : Modbus.Adu} (wf : a.WellFormed) (room : ReadRoom c role (e.view s)) :
    Enabled c (e.view s) (e.inbound role conn s a) :=
  e.inbound_enabled h role conn s a wf room

/-- Every HMI demand has a defined transition, with the engine choosing
its identifier, including invalid, full and closed cases [TCP 4.4.1.2]. -/
theorem demand_agreement {σ : Type} {c : Config} {e : Engine σ}
    (h : EngineObligations c e) {s : σ} (reach : e.Reachable c s) (d : Demand) :
    Enabled c (e.view s) (d.input (e.freshTid s d.connection)) :=
  d.enabled c (e.view s) _ (h.freshTid s d.connection reach)

/-- Both world output queues expose their exact head, with no conversion
or unhandled constructor [TCP 4.4.1.3, 4.4.2.3-4]. -/
theorem world_drains (c : Config) (s : State) :
    Transition c s .drainBackend (.backend s.backend.head?)
      { s with backend := s.backend.tail } ∧
    Transition c s .drainConfirmation (.confirmation s.confirmations.head?)
      { s with confirmations := s.confirmations.tail } :=
  ⟨.drainBackend s, .drainConfirmation s⟩

/-- An incomplete receive buffer is smaller than a single maximum ADU.
The retained suffix has no arbitrary cap: its bound follows from MBAP's
length field [APP 4.1; TCP 3.1.2-3.1.3]. -/
theorem incomplete_bytes_bounded {bs : Bytes} (h : Modbus.decodeFrame bs = .needMore) :
    bs.length < 260 := by
  unfold Modbus.decodeFrame at h
  simp only [Modbus.scanPrefix_short] at h
  split at h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · simp only [List.length_cons, Modbus.maxPduLength] at *
          omega
        · cases h
  · rename_i hshort
    cases bs with
    | nil => simp
    | cons a bs =>
      cases bs with
      | nil => simp
      | cons b bs =>
        cases bs with
        | nil => simp
        | cons c bs =>
          cases bs with
          | nil => simp
          | cons d bs =>
            cases bs with
            | nil => simp
            | cons e bs =>
              cases bs with
              | nil => simp
              | cons f bs =>
                cases bs with
                | nil => simp
                | cons g bs => exact False.elim (hshort a b c d e f g bs rfl)

def receiveSize : RecvBuffer → Nat
  | .stopped => 0
  | .bytes bs => bs.length

theorem receive_memory_bounded {b : RecvBuffer} (hb : b.Incomplete) : receiveSize b < 260 := by
  cases b with
  | stopped => decide
  | bytes bs => exact incomplete_bytes_bounded hb

theorem read_memory_bounded {σ : Type} {c : Config} {e : Engine σ} {role : Role} {conn : Nat}
    {s t : σ} {b b' : RecvBuffer} {more : Bytes}
    (read : e.Read c role conn s b more t b') (initial : b.Incomplete) : receiveSize b' < 260 :=
  receive_memory_bounded (read.incomplete initial)

#print axioms output_refines_protocol
#print axioms input_agreement
#print axioms demand_agreement
#print axioms tcp_write_accepts
#print axioms receive_memory_bounded
#print axioms read_memory_bounded

end Spec.Agreement
