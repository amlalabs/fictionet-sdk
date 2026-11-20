import ModbusEngineSpec.Satisfiable
import ModbusProgress

/-! # The old driver obligation conflicted with the engine obligations

`Interface.Engine.Driver` used to quantify over every receive buffer,
including buffers that already held complete ADUs. A read must then frame
every ADU in the buffer at once (`Engine.Read.needMore` and `.error` feed
all of them, under `FeedRoom`), or be blocked, which needs no room at all.
With one output place (`tcpLimit = 1`), after a server connection opens,
take a buffer of two complete serial-only requests and no new bytes: there
is room for the first, and the first takes the only place
(`Transition.serialOnly` makes its slot, `held` = 1), so there is none for
the second. No read applies, so `old_driver_conflict` shows that no engine
meeting `EngineObligations` has a driver meeting the old obligation.

A driver never keeps such a buffer: a read consumes from TCP only the ADUs
it admits, so it buffers only an incomplete tail, and unread ADUs stay in
TCP, which is TCP's own flow control [TCP 3.1.2, 4.1, 4.3.2]. The fixed
`Driver` quantifies over incomplete buffers (`RecvBuffer.Incomplete`), the
only kind a read leaves (`Engine.Read.incomplete`). The old buffer is
rejected (`twoAdus_rejected`), every engine has a driver
(`Satisfiable.driver_exists`), and when the same two requests arrive from
TCP the driver feeds the first and leaves the second in TCP
(`fixed_backpressure`). -/

namespace ModbusDriverConflict

open Spec Spec.Interface ModbusEngineImpossibility
open scoped Modbus

variable {σ : Type}

/-- The former `Interface.Engine.Driver`, unchanged: it quantified over every
buffer. -/
def OldDriver (c : Config) (e : Engine σ) (role : Role) (conn : Nat)
    (read : σ → RecvBuffer → Bytes → σ × RecvBuffer × Bytes) : Prop :=
  ∀ s buf more, let result := read s buf more
    ∃ taken, more = taken ++ result.2.2 ∧
      e.Read c role conn s buf taken result.1 result.2.1 ∧
      (result.2.2 = [] ∨ ¬ReadRoom c role (e.view result.1) ∨ result.2.1 = .stopped)

/-- A serial-only request (Read Exception Status, [APP] 6.7). -/
def adu : Modbus.Adu := ⟨0, 0, Wire.byte 255, [0x07]⟩

theorem adu_valid : adu.WellFormed := by decide

/-- Two complete requests in one buffer ([TCP] 3.1.2). -/
def twoAdus : Bytes := Modbus.encodeAdu adu ++ Modbus.encodeAdu adu

theorem twoAdus_stream :
    Modbus.Interface.readStream twoAdus = ([adu, adu], .needMore []) := by
  have := Modbus.Interface.readStream_encodeAdu adu [] adu_valid
  rw [List.append_nil] at this
  rw [twoAdus, Modbus.Interface.readStream_encodeAdu adu _ adu_valid, this,
    Modbus.Interface.readStream_of_needMore (bs := []) rfl]

theorem witnessData_valid :
    witnessData.WellFormed witnessConfig.caps.supportsIdentification := by
  simp [DataModel.WellFormed, witnessData, witnessConfig]

theorem open_only : ∀ o t, Transition witnessConfig (initial witnessData)
    (.opened 0 0 502 1025 .server) o t → t = opened witnessData := by
  intro o t h; cases h; rfl

theorem serial_only : ∀ o t, Transition witnessConfig (opened witnessData) serial o t →
    t = idle witnessData := by
  intro o t h
  cases h with
  | wrongProtocol _ _ _ bad => exact absurd rfl bad
  | closedIndication _ _ closed => exact absurd (by simp [Open, opened, initial]) closed
  | busySerial _ _ _ _ _ _ full => simp [opened, initial, witnessConfig] at full
  | serialOnly => rfl

/-- The engine after a server connection opens on port 502. -/
def opened1 (e : Engine σ) : σ :=
  (e.step (e.start witnessData) (.opened 0 0 502 1025 .server)).2

theorem opened1_view {e : Engine σ} (h : EngineObligations witnessConfig e) :
    e.Reachable witnessConfig (opened1 e) ∧ e.view (opened1 e) = opened witnessData := by
  have r0 : e.Reachable witnessConfig (e.start witnessData) := .start _ witnessData_valid
  have v0 := h.start _ witnessData_valid
  have en : Enabled witnessConfig (e.view (e.start witnessData)) (.opened 0 0 502 1025 .server) := by
    rw [v0]; exact ⟨_, _, step_open _ _ (by decide)⟩
  have tr := h.step _ _ r0 en
  rw [v0] at tr
  exact ⟨.step _ _ r0 en, open_only _ _ tr⟩

/-- Every engine meeting its obligations reads `adu` as the serial-only
indication `serial` ([TCP] 4.4.2.2). -/
theorem indication_adu {e : Engine σ} (h : EngineObligations witnessConfig e) :
    e.indication adu = ⟨0, 0, Wire.byte 255, .serialOnly 7⟩ := by
  obtain ⟨ind, hind, h1, h2, h3, h4⟩ := h.indication adu adu_valid
  have dec : Modbus.decodeRequest adu.pdu = .ok .readExceptionStatus := rfl
  have hind' : ind = .serialOnly 7 := by
    cases hind with
    | decoded hw hq => rw [dec] at hw; cases hw; cases hq
    | serialOnly hw _ => rw [dec] at hw; cases hw; rfl
    | serialRejected hw _ => rw [dec] at hw; cases hw
    | invalid _ hw => rw [dec] at hw; cases hw
    | rejected _ _ hw _ => rw [dec] at hw; cases hw
    | unusable hw _ => rw [dec] at hw; cases hw
  subst hind'
  revert h1 h2 h3 h4
  generalize e.indication adu = env
  obtain ⟨t, p, u, x⟩ := env
  intro h1 h2 h3 h4
  simp only [adu] at h1 h2 h3 h4
  subst h3 h4
  congr
  · exact Fin.ext h1
  · exact Fin.ext h2

/-- Feeding `adu` on the opened connection makes its slot: the one output
place is held ([TCP] 4.4.2.2, 4.3.2). -/
theorem fed_view {e : Engine σ} (h : EngineObligations witnessConfig e) :
    e.view (e.feed .server 0 (opened1 e) [adu]) = idle witnessData := by
  obtain ⟨r1, v1⟩ := opened1_view h
  have inb : e.inbound .server 0 (opened1 e) adu = serial := by
    simp only [Engine.inbound, indication_adu h, serial]
  have en : Enabled witnessConfig (e.view (opened1 e)) serial := by
    rw [v1]; exact ⟨_, _, step_serial _ _ rfl⟩
  have tr := h.step _ _ r1 en
  rw [v1] at tr
  show e.view (e.step (opened1 e) (e.inbound .server 0 (opened1 e) adu)).2 = _
  rw [inb]
  exact serial_only _ _ tr

theorem room_opened {e : Engine σ} (h : EngineObligations witnessConfig e) :
    ReadRoom witnessConfig .server (e.view (opened1 e)) := by
  rw [(opened1_view h).2]
  simp [ReadRoom, TcpRoom, held, opened, initial, witnessConfig]

theorem full_fed {e : Engine σ} (h : EngineObligations witnessConfig e) :
    ¬ReadRoom witnessConfig .server (e.view (e.feed .server 0 (opened1 e) [adu])) := by
  rw [fed_view h]
  simp only [ReadRoom, TcpRoom, idle_held]
  simp [witnessConfig]

/-- The conflict: no engine that meets `EngineObligations` has a driver
meeting the old obligation, for any read function. -/
theorem old_driver_conflict (e : Engine σ) (h : EngineObligations witnessConfig e)
    (read : σ → RecvBuffer → Bytes → σ × RecvBuffer × Bytes) :
    ¬OldDriver witnessConfig e .server 0 read := by
  intro hd
  have H := hd (opened1 e) (.bytes twoAdus) []
  generalize read (opened1 e) (.bytes twoAdus) [] = res at H
  obtain ⟨s', b', rem⟩ := res
  obtain ⟨taken, hsplit, hr, -⟩ := H
  dsimp only at hsplit hr
  have ht : taken = [] := (List.append_eq_nil_iff.mp hsplit.symm).1
  subst ht
  cases hr with
  | blocked _ full => exact full (room_opened h)
  | needMore _ _ adus rest _ admitted _ hs =>
    rw [List.append_nil, twoAdus_stream] at hs
    simp only [Prod.mk.injEq] at hs
    obtain ⟨rfl, -⟩ := hs
    exact full_fed h admitted.2.1
  | error _ _ adus fe hdr i _ _ _ hs _ =>
    rw [List.append_nil, twoAdus_stream] at hs
    simp at hs

/-- So no engine meets both. -/
theorem no_engine_old_driver :
    ¬∃ (σ : Type) (e : Engine σ) (read : σ → RecvBuffer → Bytes → σ × RecvBuffer × Bytes),
      EngineObligations witnessConfig e ∧ OldDriver witnessConfig e .server 0 read := by
  rintro ⟨σ, e, read, h, hd⟩
  exact old_driver_conflict e h read hd

/-- The fixed `Driver` no longer quantifies over the conflicting buffer: it
holds a complete ADU, which no read leaves. -/
theorem twoAdus_rejected : ¬(RecvBuffer.bytes twoAdus).Incomplete := by
  intro hb
  have hb' : Modbus.decodeFrame (Modbus.encodeAdu adu ++ Modbus.encodeAdu adu) = .needMore := hb
  rw [Modbus.Interface.decodeFrame_encodeAdu _ _ adu_valid] at hb'
  cases hb'

/-- Under the fixed obligation, every engine meeting `EngineObligations`
has a driver, and when the same two requests arrive from TCP every such
driver feeds the first and leaves the second in TCP until there is room
[TCP 3.1.2, 4.1, 4.3.2]. -/
theorem fixed_backpressure (e : Engine σ) (h : EngineObligations witnessConfig e) :
    (∃ read, e.Driver witnessConfig .server 0 read) ∧
      ∀ read, e.Driver witnessConfig .server 0 read →
        read (opened1 e) (.bytes []) twoAdus =
            (e.feed .server 0 (opened1 e) [adu], .bytes [], Modbus.encodeAdu adu) ∧
          e.view (e.feed .server 0 (opened1 e) [adu]) = idle witnessData :=
  ⟨Satisfiable.driver_exists _ e _ _, fun _ hd =>
    ⟨Satisfiable.driver_backpressure hd adu_valid adu_valid (room_opened h) (full_fed h),
      fed_view h⟩⟩

/-- The example engine of `Satisfiable`, on the conflict's configuration. -/
theorem example_backpressure :
    let e := Satisfiable.engine witnessConfig
    (∃ read, e.Driver witnessConfig .server 0 read) ∧
      ∀ read, e.Driver witnessConfig .server 0 read →
        read (opened1 e) (.bytes []) twoAdus =
            (e.feed .server 0 (opened1 e) [adu], .bytes [], Modbus.encodeAdu adu) ∧
          e.view (e.feed .server 0 (opened1 e) [adu]) = idle witnessData :=
  fixed_backpressure (Satisfiable.engine witnessConfig) (Satisfiable.satisfiable witnessConfig)

#print axioms old_driver_conflict
#print axioms no_engine_old_driver
#print axioms twoAdus_rejected
#print axioms fixed_backpressure
#print axioms example_backpressure

end ModbusDriverConflict
