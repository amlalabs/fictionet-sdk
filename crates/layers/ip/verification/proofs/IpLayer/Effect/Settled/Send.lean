import IpLayer.Effect.Settled.Calls

/-! # What only a configuration and the setters write, through `want` and `prepare`

`Layer::want` and `Layer::prepare` keep `fitted` of the host: a want writes when to ask again; a
prepare moves the clock, settles the owed messages and ends the reassemblies that are due. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_ip IpLayerWire

set_option autoImplicit false

namespace IpEffect

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

local notation "IpState" => Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6
local notation "Mem" => memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6

local macro "pop" h:ident : tactic =>
  `(tactic| obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h)

theorem want_fit {mem : Mem} {ip next : IpState} {now : U64} {send : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading}
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.want
      mem ip now send = ok next) : SameFit ip.host next.host := by
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.want at run
  iterate 4 pop run
  split at run
  · pop run; pop run
    split at run
    · pop run; cases Library.ok_inj run; exact rfl
    · cases Library.ok_inj run; exact rfl
  · cases Library.ok_inj run; exact rfl

theorem prepare_fit {mem : Mem} {ip next : IpState} {now : U64}
    {header : Option (layer.Header (fictionet_interface_packets.Frame U32))}
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.prepare
      mem ip now = ok (header, next)) : SameFit ip.host next.host := by
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.prepare at run
  pop run; pop run; pop run
  obtain ⟨clocked, clock, run⟩ := Library.bind_ok_inv run
  have atClock : SameFit ip.host clocked := by
    split at clock
    · have set := set_now_fit clock
      exact Eq.trans set rfl
    · cases Library.ok_inj clock; exact .refl _
  obtain ⟨pathed, paths, run⟩ := Library.bind_ok_inv run
  have atPaths : SameFit ip.host pathed := atClock.trans (path_mtu_clock_fit paths)
  obtain ⟨settledHost, settle, run⟩ := Library.bind_ok_inv run
  have atSettle : SameFit ip.host settledHost := by
    split at settle
    · exact atPaths.trans (settle_owed_fit settle)
    · cases Library.ok_inj settle; exact atPaths
  obtain ⟨expired, expire, run⟩ := Library.bind_ok_inv run
  have atExpire : SameFit ip.host expired.host := by
    split at expire
    · pop expire; pop expire
      split at expire
      · exact atSettle.trans (expire_fit expire)
      · cases Library.ok_inj expire; exact atSettle
    · cases Library.ok_inj expire; exact atSettle
  obtain ⟨front, -, run⟩ := Library.bind_ok_inv run
  cases front with
  | none => cases (Library.ok_pair_inj run).2; exact atExpire
  | some _ =>
    pop run
    cases waiting : expired.retry with
    | none =>
      rw [waiting] at run; dsimp only at run
      split at run <;> (cases (Library.ok_pair_inj run).2; exact atExpire)
    | some pair =>
      rw [waiting] at run
      rcases pair with ⟨_, retry⟩
      dsimp only at run; pop run
      split at run
      · cases retry with
        | At _ =>
          dsimp only at run
          split at run
          · obtain ⟨_, unblocked, run⟩ := Library.bind_ok_inv run
            cases (Library.ok_pair_inj run).2
            exact atExpire.trans (unblocked_fit unblocked)
          · cases (Library.ok_pair_inj run).2; exact atExpire
        | OnLowerProgress => cases (Library.ok_pair_inj run).2; exact atExpire
      · obtain ⟨_, unblocked, run⟩ := Library.bind_ok_inv run
        cases (Library.ok_pair_inj run).2
        exact atExpire.trans (unblocked_fit unblocked)

end IpEffect
