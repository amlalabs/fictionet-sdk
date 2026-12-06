import FictionetLayerTcp.Groups.Tcp_Insts_Fictionet_interface_streamsCallsTcpNameTupleTcpSettingStatusCallError_set
import TcpLayer.Effect.Stream.NamedMut
import Library

/-! A setting updates the clock and applies to the currently named row.
`calls_set_effect` is the only proof that unfolds the translated method. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {M Bf Rn Rw Ow : Type}

def clockedStreamRow (clock : U64) (row : conn.Conn Bf Rn) : conn.Conn Bf Rn :=
  { row with now := if clock > row.now then clock else row.now }

theorem clocked_stream_now (clock : U64) (row : conn.Conn Bf Rn) :
    (if clock > row.now then ok clock else ok row.now) = ok (clockedStreamRow clock row).now := by
  unfold clockedStreamRow
  split <;> rfl

inductive CallsSetRun (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow)
    (now : fictionet_core.Time) (slot : fictionet_interface_streams.tcp.TcpName)
    (settings : fictionet_interface_streams.tcp.TcpSetting) :
    fictionet_interface_streams.Called fictionet_interface_streams.tcp.TcpSetting user.CallError →
    Tcp M Bf Rn Rw Ow → Prop
  | gone {clock working restore} (time : Tcp.step_clock mem s now = ok (clock, working))
      (named : stream.Tcp.named_mut mem working slot = ok (none, restore)) :
      CallsSetRun mem s now slot settings (.Gone .ConnectionDoesNotExist) (restore none)
  | applied {clock working row restore updated} (time : Tcp.step_clock mem s now = ok (clock, working))
      (named : stream.Tcp.named_mut mem working slot = ok (some row, restore))
      (setting : conn.Conn.apply_setting
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        (clockedStreamRow clock row) settings = ok updated) :
      CallsSetRun mem s now slot settings .Taken (restore (some updated))

theorem calls_set_effect (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow)
    (now : fictionet_core.Time) (slot : fictionet_interface_streams.tcp.TcpName)
    (settings : fictionet_interface_streams.tcp.TcpSetting)
    (answer : fictionet_interface_streams.Called fictionet_interface_streams.tcp.TcpSetting user.CallError)
    (s' : Tcp M Bf Rn Rw Ow) :
    Tcp.Insts.Fictionet_interface_streamsCallsTcpNameTupleTcpSettingStatusCallError.set
      mem s now slot settings = ok (answer, s') ↔ CallsSetRun mem s now slot settings answer s' := by
  unfold Tcp.Insts.Fictionet_interface_streamsCallsTcpNameTupleTcpSettingStatusCallError.set
  constructor
  · intro run
    obtain ⟨⟨clock, working⟩, time, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨found, restore⟩, named, run⟩ := Library.bind_ok_inv run
    dsimp only at run
    cases found with
    | none =>
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
      exact .gone (time := time) (named := named)
    | some row =>
      have live := (named_mut_live named).left
      cases state : row.incarnation.state
      case Closed => exact False.elim (live state)
      all_goals
        simp only [state, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at run
        rw [← state, clocked_stream_now, bind_ok] at run
        obtain ⟨updated, setting, final⟩ := Library.bind_ok_inv run
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj final
        exact .applied (time := time) (named := named) (setting := setting)
  · intro run
    match run with
    | .gone (restore := _) (time := time) (named := named) => simp only [time, named, bind_ok, uncurry_apply_pair]
    | .applied (row := row) (restore := _) (updated := _) (time := time) (named := named) (setting := setting) =>
      have live := (named_mut_live named).left
      simp only [time, named, bind_ok, uncurry_apply_pair]
      cases state : row.incarnation.state
      case Closed => exact False.elim (live state)
      all_goals
        simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
        rw [← state, clocked_stream_now, bind_ok]
        erw [setting, bind_ok]

end TcpEffect
