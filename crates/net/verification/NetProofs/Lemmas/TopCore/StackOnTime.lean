import NetProofs.Lemmas.TopCore.Support

/-! # `NetTopCore`: the four-layer stack state and `StackOnTime` -/

open Aeneas Aeneas.Std Result
open fictionet_stack
open scoped TcpLayerTop

set_option autoImplicit false

namespace NetTopCore

variable {R MB : Usize}


/-! ## 3. Four-layer stack assembly and `StackOnTime` -/

/-- Assembles the right-associated four-layer `StackState`
(`Chain Link (Chain Ip (Pair Tcp Udp))`) from `st : Stack`, `tcp₀`, and `udp₀`. -/
def netStackOf {M Bf Rn Rw Ow UX UM UP UR UAD : Type}
    (st : Stack R MB)
    (tcp₀ : fictionet_layer_tcp.Tcp M Bf Rn Rw Ow)
    (udp₀ : fictionet_layer_udp.Udp UX UM UP UR UAD) :
    Machines.Calls.StackState
      ArrayLink
      (ArrayIp R MB)
      (fictionet_layer_tcp.Tcp M Bf Rn Rw Ow)
      (fictionet_layer_udp.Udp UX UM UP UR UAD)
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      (fictionet_interface_streams.Notice
        fictionet_interface_streams.tcp.TcpRowReport
        fictionet_interface_streams.tcp.TcpError)
      (fictionet_interface_datagrams_with_ports.FromUdp Usize (Slice U8)
        fictionet_interface_datagrams.IcmpMessage)
      (fictionet_interface_datagrams.PortUnreachable
        (fictionet_interface_datagrams.Datagram (Slice U8)))
      fictionet_interface_streams.tcp.TcpError
      fictionet_interface_datagrams_with_ports.RecvError
      (fictionet_interface_packets.Frame U32)
      (fictionet_interface_datagrams.IpSend U32 Unit)
      fictionet_core.layer.NoUnit
      fictionet_core.layer.NoUnit
      fictionet_interface_datagrams.SendRefusal
      Unit
      Unit :=
  { lower := st.link
    upper :=
      { lower := st.ip
        upper :=
          { first := tcp₀
            first_number := fictionet_layer_tcp.PROTOCOL
            second := udp₀
            second_number := fictionet_layer_udp.PROTOCOL
            turn := .First
            holder := .First }
        pending := .Nothing }
    pending := .Nothing }

/-- **Stack driven-run timeliness & joined-log form (`StackOnTime`)**:
in state `s` reached at clock `T` by a `DrivenReach` run, there exist combined
four-part RFC log `g` and outer boundary trace `H` such that:
1. Link and IP logs are joined (`Joined`), and IP is joined to the `(TCP, UDP)`
   transport pair (`JoinedPairRecorded`), IP's own history read with the
   lesson calls `ci` picks and the answers `ai` picks taken out;
2. Outer wire frames and transport calls/answers in `H` match the link wire
   side and transport user sides (`belows`, `came`, `downs`, `aboves`, `outs`);
3. None of the four RFC specs (Link, IP, TCP, UDP) missed any deadline up to
   time `T` (`OnTimeAt` holds on all four projected logs), the deadlines
   being the ones each spec sets, deferrals in its log included;
4. Every deferral recorded in `H` and in what crossed each part's sides is
   one the run made (`D`). -/
def StackOnTime
    {E₁ B₁ U₁ W₁ D₁ E₂ B₂ U₂ W₂ D₂ E₃ B₃ U₃ W₃ D₃ E₄ B₄ U₄ W₄ D₄ : Type}
    {L L₂ A₀ B₀ Bl Ab Ab' Ab₁ Ab₂ Rf Rf' Ur Ur₁ Ur₂ Rq Rq₀ Rq₁ Rq₂ Rd N KA KB
      Q A Q₂ A₂ Q₃ X₃ Q₄ X₄ : Type}
    (ci : Q₂ → Bool) (ai : A₂ → Bool)
    (num : fictionet_core.layer.Routed Ab')
    (r₁ : Machines.Rfc E₁ B₁ U₁ W₁ D₁)
    (rd₁ : Machines.Reading B₁ U₁ W₁ D₁
      (Machines.Calls.Took Bl N) (Machines.Calls.Told Ab A N)
      (Machines.Calls.Asked Rq Ur Q) (Machines.Calls.Item Rd Rf))
    (r₂ : Machines.Rfc E₂ B₂ U₂ W₂ D₂)
    (rd₂ : Machines.Reading B₂ U₂ W₂ D₂
      (Machines.Calls.Took Ab N) (Machines.Calls.Told Ab' A₂ N)
      (Machines.Calls.Asked Rq₀ (fictionet_core.layer.PairRefusal Ab' Rf') Q₂)
      (Machines.Calls.Item Rq Ur))
    (r₃ : Machines.Rfc E₃ B₃ U₃ W₃ D₃)
    (rd₃ : Machines.Reading B₃ U₃ W₃ D₃
      (Machines.Calls.Took Ab' N) (Machines.Calls.Told Ab₁ X₃ N)
      (Machines.Calls.Asked Rq₁ Ur₁ Q₃) (Machines.Calls.Item Rq₀ Rf'))
    (r₄ : Machines.Rfc E₄ B₄ U₄ W₄ D₄)
    (rd₄ : Machines.Reading B₄ U₄ W₄ D₄
      (Machines.Calls.Took Ab' N) (Machines.Calls.Told Ab₂ X₄ N)
      (Machines.Calls.Asked Rq₂ Ur₂ Q₄) (Machines.Calls.Item Rq₀ Rf'))
    (s : Machines.Calls.StackState L L₂ A₀ B₀ Ab' Ab₁ Ab₂ Rf' Ur₁ Ur₂
      Rq Rq₀ Rq₁ Rq₂ N KA KB)
    (T : Nat) (D : List Nat) : Prop :=
  ∃ (g : List (Machines.Calls.Part E₁ E₂ E₃ E₄))
    (H : List (Machines.Calls.StackEv Bl Ab₁ Ab₂ Rq₁ Rq₂ Ur₁ Ur₂ Rd Rf Q₃ X₃ Q₄ X₄ N))
    (h₁ : _) (h₂ : _) (h₃ : _) (h₄ : _)
    (hI : List (Machines.Calls.Ev Ab (fictionet_core.layer.Either Ab₁ Ab₂)
      (fictionet_core.layer.Either Rq₁ Rq₂) (fictionet_core.layer.Either Ur₁ Ur₂)
      Rq Ur (fictionet_core.layer.Either Q₃ Q₄) (fictionet_core.layer.Either X₃ X₄) N))
    (Hp : _),
    Machines.Calls.Joined r₁ rd₁ r₂ rd₂ (Machines.Calls.bottoms g) h₁ (Machines.Calls.middles g) h₂ ∧
    Machines.Calls.JoinedPairRecorded ci ai r₂ rd₂ r₃ rd₃ r₄ rd₄ num
      s.upper.upper.first_number s.upper.upper.second_number
      (Machines.Calls.middles g) h₂ (Machines.Calls.firsts g) h₃ (Machines.Calls.seconds g) h₄ Hp ∧
    Machines.Calls.belows H = Machines.Calls.belows h₁ ∧
    Machines.Calls.came H = Machines.Calls.came h₁ ∧
    Machines.Calls.downs H = Machines.Calls.downs h₁ ∧
    Machines.Calls.aboves H = Machines.Calls.aboves Hp ∧
    Machines.Calls.outs H = Machines.Calls.ups hI ∧
    Machines.Calls.outs hI = Machines.Calls.ups Hp ∧
    Machines.Calls.deferreds H ⊆ D ∧ Machines.Calls.deferreds h₁ ⊆ D ∧
    Machines.Calls.deferreds h₂ ⊆ D ∧ Machines.Calls.deferreds h₃ ⊆ D ∧
    Machines.Calls.deferreds h₄ ⊆ D ∧
    Machines.Calls.OnTimeAt r₁ (Machines.Calls.bottoms g) T ∧
    Machines.Calls.OnTimeAt r₂ (Machines.Calls.middles g) T ∧
    Machines.Calls.OnTimeAt r₃ (Machines.Calls.firsts g) T ∧
    Machines.Calls.OnTimeAt r₄ (Machines.Calls.seconds g) T

/-- `StackMeetsRfcBelow` together with initial `Recoverable [] 0` on all four
layers implies `StackOnTime` on every `DrivenReach` run, IP's lessons the
ones `ci` and `ai` pick. -/
theorem stackOnTime_of_below
    {E₁ B₁ U₁ W₁ D₁ E₂ B₂ U₂ W₂ D₂ E₃ B₃ U₃ W₃ D₃ E₄ B₄ U₄ W₄ D₄ : Type}
    {L L₂ A₀ B₀ Bl Ab Ab' Ab₁ Ab₂ Rf Rf' Ur Ur₁ Ur₂ Rq Rq₀ Rq₁ Rq₂ Rd N KL KL₂ KA KB
      Q A Q₂ A₂ Q₃ X₃ Q₄ X₄ : Type}
    {num : fictionet_core.layer.Routed Ab'}
    {l₁ : fictionet_core.layer.Takes L Bl Ab Rf Ur Rq Rd N KL}
    {l₂ : fictionet_core.layer.Takes L₂ Ab Ab' Ur (fictionet_core.layer.PairRefusal Ab' Rf') Rq₀ Rq N KL₂}
    {u₁ : fictionet_core.layer.Takes A₀ Ab' Ab₁ Rf' Ur₁ Rq₁ Rq₀ N KA}
    {u₂ : fictionet_core.layer.Takes B₀ Ab' Ab₂ Rf' Ur₂ Rq₂ Rq₀ N KB}
    {Lesson₁ Lesson₂ : Type} {tell₂ : fictionet_core.layer.Told L₂ Lesson₂}
    {read₂ : fictionet_core.layer.Learns (fictionet_core.layer.Pair A₀ B₀ Ab' Ab₁ Rf' Ur₁ Rq₁ Rq₀ N KA Ab₂ Ur₂ Rq₂ Rq₀ N KB Rq₂) Lesson₂}
    {tell₁ : fictionet_core.layer.Told L Lesson₁}
    {read₁ : fictionet_core.layer.Learns (fictionet_core.layer.Chain L₂ (fictionet_core.layer.Pair A₀ B₀ Ab' Ab₁ Rf' Ur₁ Rq₁ Rq₀ N KA Ab₂ Ur₂ Rq₂ Rq₀ N KB Rq₂) (fictionet_core.layer.Either Rq₁ Rq₂) Rq₀ N) Lesson₁}
    {api₁ : Machines.Calls.Api L Q A} {api₂ : Machines.Calls.Api L₂ Q₂ A₂}
    {a₃ : Machines.Calls.Api A₀ Q₃ X₃} {a₄ : Machines.Calls.Api B₀ Q₄ X₄}
    {r₁ : Machines.Rfc E₁ B₁ U₁ W₁ D₁}
    {rd₁ : Machines.Reading B₁ U₁ W₁ D₁ (Machines.Calls.Took Bl N) (Machines.Calls.Told Ab A N)
      (Machines.Calls.Asked Rq Ur Q) (Machines.Calls.Item Rd Rf)}
    {r₂ : Machines.Rfc E₂ B₂ U₂ W₂ D₂}
    {rd₂ : Machines.Reading B₂ U₂ W₂ D₂ (Machines.Calls.Took Ab N) (Machines.Calls.Told Ab' A₂ N)
      (Machines.Calls.Asked Rq₀ (fictionet_core.layer.PairRefusal Ab' Rf') Q₂)
      (Machines.Calls.Item Rq Ur)}
    {r₃ : Machines.Rfc E₃ B₃ U₃ W₃ D₃}
    {rd₃ : Machines.Reading B₃ U₃ W₃ D₃ (Machines.Calls.Took Ab' N) (Machines.Calls.Told Ab₁ X₃ N)
      (Machines.Calls.Asked Rq₁ Ur₁ Q₃) (Machines.Calls.Item Rq₀ Rf')}
    {r₄ : Machines.Rfc E₄ B₄ U₄ W₄ D₄}
    {rd₄ : Machines.Reading B₄ U₄ W₄ D₄ (Machines.Calls.Took Ab' N) (Machines.Calls.Told Ab₂ X₄ N)
      (Machines.Calls.Asked Rq₂ Ur₂ Q₄) (Machines.Calls.Item Rq₀ Rf')}
    {b₁ b₂ b₃ b₄ : Nat} {back : Rf → Bl → Prop} {bk₁ : Ur → Ab → Prop} {bk₂ : Rf' → Ab' → Prop}
    {u₃ : Ur₁ → Ab₁ → Prop} {u₄ : Ur₂ → Ab₂ → Prop}
    {Rel : Machines.Calls.StackState L L₂ A₀ B₀ Ab' Ab₁ Ab₂ Rf' Ur₁ Ur₂
      Rq Rq₀ Rq₁ Rq₂ N KA KB →
      List (Machines.Calls.Part E₁ E₂ E₃ E₄) →
      List (Machines.Calls.StackEv Bl Ab₁ Ab₂ Rq₁ Rq₂ Ur₁ Ur₂ Rd Rf Q₃ X₃ Q₄ X₄ N) → Prop}
    {sz₀ : Rd → Nat → Prop} {sz₁ : Rq → Nat → Prop} {sz₂ : Rq₀ → Nat → Prop}
    {sz₃ : Rq₁ → Nat → Prop} {sz₄ : Rq₂ → Nat → Prop}
    {ci : Q₂ → Bool} {ai : A₂ → Bool} {P : Ab → Prop}
    {ev₃ ev₄ : Option (Ab' → Prop)} {al₂ : Bool}
    {s₀ s : Machines.Calls.StackState L L₂ A₀ B₀ Ab' Ab₁ Ab₂ Rf' Ur₁ Ur₂
      Rq Rq₀ Rq₁ Rq₂ N KA KB}
    {T : Nat} {D : List Nat}
    (hm : Machines.Calls.StackMeetsRfcBelow num l₁ l₂ u₁ u₂ tell₂ read₂ tell₁ read₁ api₁ api₂ a₃ a₄
      r₁ rd₁ r₂ rd₂ r₃ rd₃ r₄ rd₄ b₁ b₂ b₃ b₄ back bk₁ bk₂ u₃ u₄ ci ai P Rel sz₀ sz₁ sz₂ sz₃ sz₄ ev₃ ev₄ al₂)
    (hstart : Rel s₀ [] [])
    (fin₁ : r₁.Recoverable [] 0) (fin₂ : r₂.Recoverable [] 0)
    (fin₃ : r₃.Recoverable [] 0) (fin₄ : r₄.Recoverable [] 0)
    (run : Machines.Calls.DrivenReach (Machines.Calls.stackT num l₁ l₂ u₁ u₂ tell₂ read₂ tell₁ read₁)
      (Machines.Calls.stackApi a₃ a₄) (Machines.Calls.pairBackUp u₃ u₄)
      (Machines.Calls.pairSized sz₃ sz₄) (Machines.Calls.stackInside num l₁ l₂ u₁ u₂ tell₂ read₂) s₀ T s D) :
    StackOnTime ci ai num r₁ rd₁ r₂ rd₂ r₃ rd₃ r₄ rd₄ s T D := by
  obtain ⟨g, H, rel, dH, o₁, o₂, o₃, o₄⟩ := hm.on_time hstart fin₁ fin₂ fin₃ fin₄ run
  obtain ⟨h₁, h₂, h₃, h₄, hI, Hp, hj, hjp, eb, ec, ed, ea, eu1, eu2, -, -, d₁, d₂, d₃, d₄⟩ :=
    hm.joined rel
  exact ⟨g, H, h₁, h₂, h₃, h₄, hI, Hp, hj, hjp, eb, ec, ed, ea, eu1, eu2, dH, List.Subset.trans d₁ dH,
    List.Subset.trans d₂ dH, List.Subset.trans d₃ dH, List.Subset.trans d₄ dH, o₁, o₂, o₃, o₄⟩

/-- `StackMeetsRfc` together with initial `Recoverable [] 0` on all four layers
implies `StackOnTime` on every `DrivenReach` run. -/
theorem stackOnTime_of_stackMeetsRfc
    {E₁ B₁ U₁ W₁ D₁ E₂ B₂ U₂ W₂ D₂ E₃ B₃ U₃ W₃ D₃ E₄ B₄ U₄ W₄ D₄ : Type}
    {L L₂ A₀ B₀ Bl Ab Ab' Ab₁ Ab₂ Rf Rf' Ur Ur₁ Ur₂ Rq Rq₀ Rq₁ Rq₂ Rd N KL KL₂ KA KB
      Q A Q₂ A₂ Q₃ X₃ Q₄ X₄ : Type}
    {num : fictionet_core.layer.Routed Ab'}
    {l₁ : fictionet_core.layer.Takes L Bl Ab Rf Ur Rq Rd N KL}
    {l₂ : fictionet_core.layer.Takes L₂ Ab Ab' Ur (fictionet_core.layer.PairRefusal Ab' Rf') Rq₀ Rq N KL₂}
    {u₁ : fictionet_core.layer.Takes A₀ Ab' Ab₁ Rf' Ur₁ Rq₁ Rq₀ N KA}
    {u₂ : fictionet_core.layer.Takes B₀ Ab' Ab₂ Rf' Ur₂ Rq₂ Rq₀ N KB}
    {Lesson₁ Lesson₂ : Type} {tell₂ : fictionet_core.layer.Told L₂ Lesson₂}
    {read₂ : fictionet_core.layer.Learns (fictionet_core.layer.Pair A₀ B₀ Ab' Ab₁ Rf' Ur₁ Rq₁ Rq₀ N KA Ab₂ Ur₂ Rq₂ Rq₀ N KB Rq₂) Lesson₂}
    {tell₁ : fictionet_core.layer.Told L Lesson₁}
    {read₁ : fictionet_core.layer.Learns (fictionet_core.layer.Chain L₂ (fictionet_core.layer.Pair A₀ B₀ Ab' Ab₁ Rf' Ur₁ Rq₁ Rq₀ N KA Ab₂ Ur₂ Rq₂ Rq₀ N KB Rq₂) (fictionet_core.layer.Either Rq₁ Rq₂) Rq₀ N) Lesson₁}
    {api₁ : Machines.Calls.Api L Q A} {api₂ : Machines.Calls.Api L₂ Q₂ A₂}
    {a₃ : Machines.Calls.Api A₀ Q₃ X₃} {a₄ : Machines.Calls.Api B₀ Q₄ X₄}
    {r₁ : Machines.Rfc E₁ B₁ U₁ W₁ D₁}
    {rd₁ : Machines.Reading B₁ U₁ W₁ D₁ (Machines.Calls.Took Bl N) (Machines.Calls.Told Ab A N)
      (Machines.Calls.Asked Rq Ur Q) (Machines.Calls.Item Rd Rf)}
    {r₂ : Machines.Rfc E₂ B₂ U₂ W₂ D₂}
    {rd₂ : Machines.Reading B₂ U₂ W₂ D₂ (Machines.Calls.Took Ab N) (Machines.Calls.Told Ab' A₂ N)
      (Machines.Calls.Asked Rq₀ (fictionet_core.layer.PairRefusal Ab' Rf') Q₂)
      (Machines.Calls.Item Rq Ur)}
    {r₃ : Machines.Rfc E₃ B₃ U₃ W₃ D₃}
    {rd₃ : Machines.Reading B₃ U₃ W₃ D₃ (Machines.Calls.Took Ab' N) (Machines.Calls.Told Ab₁ X₃ N)
      (Machines.Calls.Asked Rq₁ Ur₁ Q₃) (Machines.Calls.Item Rq₀ Rf')}
    {r₄ : Machines.Rfc E₄ B₄ U₄ W₄ D₄}
    {rd₄ : Machines.Reading B₄ U₄ W₄ D₄ (Machines.Calls.Took Ab' N) (Machines.Calls.Told Ab₂ X₄ N)
      (Machines.Calls.Asked Rq₂ Ur₂ Q₄) (Machines.Calls.Item Rq₀ Rf')}
    {b₁ b₂ b₃ b₄ : Nat} {back : Rf → Bl → Prop} {bk₁ : Ur → Ab → Prop} {bk₂ : Rf' → Ab' → Prop}
    {u₃ : Ur₁ → Ab₁ → Prop} {u₄ : Ur₂ → Ab₂ → Prop}
    {Rel : Machines.Calls.StackState L L₂ A₀ B₀ Ab' Ab₁ Ab₂ Rf' Ur₁ Ur₂
      Rq Rq₀ Rq₁ Rq₂ N KA KB →
      List (Machines.Calls.Part E₁ E₂ E₃ E₄) →
      List (Machines.Calls.StackEv Bl Ab₁ Ab₂ Rq₁ Rq₂ Ur₁ Ur₂ Rd Rf Q₃ X₃ Q₄ X₄ N) → Prop}
    {sz₀ : Rd → Nat → Prop} {sz₁ : Rq → Nat → Prop} {sz₂ : Rq₀ → Nat → Prop}
    {sz₃ : Rq₁ → Nat → Prop} {sz₄ : Rq₂ → Nat → Prop}
    {s₀ s : Machines.Calls.StackState L L₂ A₀ B₀ Ab' Ab₁ Ab₂ Rf' Ur₁ Ur₂
      Rq Rq₀ Rq₁ Rq₂ N KA KB}
    {T : Nat} {D : List Nat}
    (hm : Machines.Calls.StackMeetsRfc num l₁ l₂ u₁ u₂ tell₂ read₂ tell₁ read₁ api₁ api₂ a₃ a₄
      r₁ rd₁ r₂ rd₂ r₃ rd₃ r₄ rd₄ b₁ b₂ b₃ b₄ back bk₁ bk₂ u₃ u₄ Rel sz₀ sz₁ sz₂ sz₃ sz₄)
    (hstart : Rel s₀ [] [])
    (fin₁ : r₁.Recoverable [] 0) (fin₂ : r₂.Recoverable [] 0)
    (fin₃ : r₃.Recoverable [] 0) (fin₄ : r₄.Recoverable [] 0)
    (run : Machines.Calls.DrivenReach (Machines.Calls.stackT num l₁ l₂ u₁ u₂ tell₂ read₂ tell₁ read₁)
      (Machines.Calls.stackApi a₃ a₄) (Machines.Calls.pairBackUp u₃ u₄)
      (Machines.Calls.pairSized sz₃ sz₄) (Machines.Calls.stackInside num l₁ l₂ u₁ u₂ tell₂ read₂) s₀ T s D) :
    StackOnTime (fun _ => false) (fun _ => false) num r₁ rd₁ r₂ rd₂ r₃ rd₃ r₄ rd₄ s T D :=
  stackOnTime_of_below hm.toBelow hstart fin₁ fin₂ fin₃ fin₄ run

end NetTopCore
