import IpLayer.Effect.Settled.Calls

/-! # What only a configuration and the setters write, through `want` and `prepare`

`Layer::want` and `Layer::prepare` keep `fitted` of the host: a want writes the clock, the path
tables and the hop it chose; a prepare moves the clock, settles the owed messages and ends the
reassemblies that are due. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_ip IpLayerWire

set_option autoImplicit false

namespace IpEffect

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

local notation "IpState" => Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6
local notation "Mem" => memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6

local macro "pop" h:ident : tactic =>
  `(tactic| obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h)

theorem want_fit {mem : Mem} {ip next : IpState} {now : U64} {send : fictionet_interface_datagrams.IpSend U32 Unit}
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want
      mem ip now send = ok next) : SameFit ip.host next.host := by
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.want at run
  pop run; pop run; pop run
  split at run
  · pop run
    cases source : send.source with
    | V4 _ =>
      rw [source] at run
      cases destination : send.destination with
      | V4 _ =>
        rw [destination] at run; pop run; pop run
        obtain ⟨hop, -, run⟩ := Library.bind_ok_inv run
        obtain ⟨⟨config, _, _⟩, chosen, run⟩ := Library.bind_ok_inv run
        simp only [Std.uncurry_apply_pair] at run
        obtain rfl : config = ip.host.config := by
          cases hop with
          | none => exact (Prod.mk.inj (Library.ok_inj chosen)).1.symm
          | some _ =>
            pop chosen
            obtain ⟨⟨first, _⟩, cached, chosen⟩ := Library.bind_ok_inv chosen
            simp only [Std.uncurry_apply_pair] at chosen
            have same : first = ip.host.config := by
              split at cached
              · split at cached
                · pop cached; pop cached; pop cached; pop cached; pop cached; pop cached
                  exact (Library.ok_pair_inj cached).1.symm
                · exact (Library.ok_pair_inj cached).1.symm
              · exact (Library.ok_pair_inj cached).1.symm
            split at chosen
            · pop chosen; exact (Prod.mk.inj (Library.ok_inj chosen)).1.symm.trans same
            · pop chosen; exact (Prod.mk.inj (Library.ok_inj chosen)).1.symm.trans same
        split at run
        · cases Library.ok_inj run; exact rfl
        · pop run; split at run
          · pop run; cases Library.ok_inj run; exact rfl
          · cases Library.ok_inj run; exact rfl
      | V6 _ =>
        rw [destination] at run; pop run
        split at run
        · pop run; cases Library.ok_inj run; exact rfl
        · cases Library.ok_inj run; exact rfl
    | V6 _ =>
      rw [source] at run; pop run
      split at run
      · pop run; cases Library.ok_inj run; exact rfl
      · cases Library.ok_inj run; exact rfl
  · cases Library.ok_inj run; exact rfl

theorem prepare_fit {mem : Mem} {ip next : IpState} {now : U64}
    {header : Option (layer.Header (fictionet_interface_packets.Frame U32))}
    (run : Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare
      mem ip now = ok (header, next)) : SameFit ip.host next.host := by
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.prepare at run
  pop run; pop run; pop run
  obtain ⟨clocked, clock, run⟩ := Library.bind_ok_inv run
  have atClock : SameFit ip.host clocked := by
    split at clock
    · have set := set_now_fit clock
      exact Eq.trans set rfl
    · cases Library.ok_inj clock; exact .refl _
  obtain ⟨parts, ticked, run⟩ := Library.bind_ok_inv run
  have atParts :
      let (c, _, _, _, _, _, _, _, l1, _, _, n4, n6, _, _, _, r4, r6, _, _, _, _, _, _, len4, len6, groups4, groups6,
        _, _, _, _, _, _, _, six, _, _, p3, p4) := parts
      ((r4, n4, r6, n6, p4, p3, six.len, c.mtu, c.any_ip, groups4, len4, groups6, len6), l1) = fitted ip.host := by
    split at ticked
    · split at ticked
      · obtain ⟨⟨_, _⟩, tick, ticked⟩ := Library.bind_ok_inv ticked
        simp only [Std.uncurry_apply_pair] at ticked
        cases Library.ok_inj ticked
        exact atClock.trans (tick_fit tick)
      · split at ticked
        · obtain ⟨⟨_, _⟩, tick, ticked⟩ := Library.bind_ok_inv ticked
          simp only [Std.uncurry_apply_pair] at ticked
          cases Library.ok_inj ticked
          exact atClock.trans (tick_fit tick)
        · cases Library.ok_inj ticked; exact atClock
    · cases Library.ok_inj ticked; exact atClock
  rcases parts with ⟨c, t, i2, t1, i3, p, t2, l, l1, i4, p1, i5, i6, i7, i8, i9, t3, t4, i10,
    i11, i12, i13, b, i14, i15, i16, a, a1, t5, p2, b1, b2, i17, i18, i19, c1, a2, t6, p3, p4⟩
  obtain ⟨pathed, paths, run⟩ := Library.bind_ok_inv run
  have atPaths : SameFit ip.host pathed := Eq.trans (path_mtu_clock_fit paths) atParts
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
