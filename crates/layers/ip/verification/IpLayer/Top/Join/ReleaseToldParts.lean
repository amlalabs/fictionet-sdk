import IpLayer.Top.Join.RefusedKeepsPaths
import IpLayer.Top.Join.RefusedOwedOnly
import IpLayer.Top.Join.ToldKeepsOwed
import IpLayer.Top.Join.ToldPathsOnly
import FictionetLayerIp.Groups.reasm_Reassembly_release
import CallTime
import Library
import FictionetLayerIp.Groups.Ip_Insts_Fictionet_coreLayerHoldsOptionRefused_release

/-! # What `Ip::release` and `Ip::path_too_big` read and write

`Ip::path_too_big` (what `Told<TooBig>::told` calls) moves the clock
(`Host::tick`) and then lowers a path MTU of the ticked host; `Ip::release`
(the `Holds` instance) answers a refused datagram it holds by moving the
clock and owing an ICMP error on the ticked host, then lets the reassembly
slot go (`crates/layers/ip/src/lib.rs`). Each reads its host only through the
ticked host (`told_ticked`, `release_ticked`); the first changes only its
path MTUs (`told_paths_only`) and keeps what the host owes
(`told_owed`), the second changes only what it owes (`release_owed_only`)
and keeps its path MTUs (`release_paths`); a release that answers no
refusal keeps the host (`release_host`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

theorem tick_ok (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) :
    ∃ n1 h1, Host.tick mem h now = ok (n1, h1) := by
  unfold Host.tick
  rw [Machines.call_time_eq]
  simp only [bind_ok]
  split
  · exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩

/-- A host whose clock already reads what a tick set it to is not moved by
the same tick. -/
theorem tick_again (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    {h h1 : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now n1 : U64}
    (ht : Host.tick mem h now = ok (n1, h1)) (h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (hn : h'.now = h1.now) : Host.tick mem h' now = ok (n1, h') := by
  unfold Host.tick at ht ⊢
  rw [Machines.call_time_eq] at ht ⊢
  simp only [bind_ok] at ht ⊢
  split at ht
  · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ht
    simp only at hn
    have hng : ¬ (Machines.callNow now > h'.now) := by
      rw [hn]
      exact lt_irrefl _
    simp only [hng, ↓reduceIte]
    rw [hn]
  · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ht
    rename_i hng
    have hng' : ¬ (Machines.callNow now > h'.now) := by
      rw [hn]
      exact hng
    simp only [hng', ↓reduceIte]
    rw [hn]

theorem tick_paths (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (p : P4 × Bool × P6 × Bool) (now : U64) :
    Host.tick mem (withPaths h p) now =
      Std.bind (Host.tick mem h now) (fun x => ok (x.1, withPaths x.2 p)) := by
  unfold Host.tick
  frame_steps

theorem tick_owed (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (o : icmp.Limit × icmp.Limit × icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64) :
    Host.tick mem (withOwed h o) now =
      Std.bind (Host.tick mem h now) (fun x => ok (x.1, withOwed x.2 o)) := by
  unfold Host.tick
  frame_steps

theorem lower_path_owed_bind {β : Type} (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (o : icmp.Limit × icmp.Limit × icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (destination : U32) (t : fictionet_interface_datagrams.TooBig)
    (K : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 → Result β) :
    Std.bind (v4.lower_path mem (withOwed h o) destination t) K =
      Std.bind (v4.lower_path mem h destination t) (fun r => K (withOwed r o)) := by
  rw [lower_path_owed, Std.bind_assoc]
  simp only [bind_ok]

theorem too_big6_owed_bind {β : Type} (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (o : icmp.Limit × icmp.Limit × icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (now : U64) (destination : U128) (mtu : U32)
    (K : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 → Result β) :
    Std.bind (Host.too_big6 mem (withOwed h o) now destination mtu) K =
      Std.bind (Host.too_big6 mem h now destination mtu) (fun r => K (withOwed r o)) := by
  rw [too_big6_owed, Std.bind_assoc]
  simp only [bind_ok]

theorem v4_refused_paths_bind {β : Type} (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : P4 × Bool × P6 × Bool) (now : U64)
    (cast : fictionet_interface_packets.LinkCast) (pk : Slice U8) (why : Refused)
    (K : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 → Result β) :
    Std.bind (v4.refused mem (withPaths h q) now cast pk why) K =
      Std.bind (v4.refused mem h now cast pk why) (fun r => K (withPaths r q)) := by
  rw [v4_refused_paths, Std.bind_assoc]
  simp only [bind_ok]

theorem v6_refused_paths_bind {β : Type} (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : P4 × Bool × P6 × Bool) (now : U64)
    (cast : fictionet_interface_packets.LinkCast) (pk : Slice U8) (why : Refused)
    (K : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 → Result β) :
    Std.bind (v6.refused mem (withPaths h q) now cast pk why) K =
      Std.bind (v6.refused mem h now cast pk why) (fun r => K (withPaths r q)) := by
  rw [v6_refused_paths, Std.bind_assoc]
  simp only [bind_ok]

/-- `path_too_big` reads its host only through the ticked host, and keeps
every other field of IP. -/
theorem told_ticked (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    {x y : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now n1 : U64}
    {H1 : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (t : fictionet_interface_datagrams.TooBig)
    (hx : Host.tick mem x.host now = ok (n1, H1)) (hy : Host.tick mem y.host now = ok (n1, H1)) :
    Ip.path_too_big mem y now t =
      Std.bind (Ip.path_too_big mem x now t) (fun z => ok { y with host := z.host }) := by
  unfold Ip.path_too_big
  rw [hx, hy]
  frame_steps

/-- `path_too_big` keeps what the host owes. -/
theorem told_owed (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (x : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (H : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (o : icmp.Limit × icmp.Limit × icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64)
    (t : fictionet_interface_datagrams.TooBig) :
    Ip.path_too_big mem { x with host := withOwed H o } now t =
      Std.bind (Ip.path_too_big mem { x with host := H } now t)
        (fun z => ok { z with host := withOwed z.host o }) := by
  unfold Ip.path_too_big
  simp only [tick_owed, Std.bind_assoc, bind_ok]
  frame_steps [lower_path_owed_bind, too_big6_owed_bind]

/-- `path_too_big` changes only the ticked host's path MTUs. -/
theorem told_paths_only (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    {s s₁ : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now n1 : U64}
    {H1 : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {t : fictionet_interface_datagrams.TooBig}
    (ht : Host.tick mem s.host now = ok (n1, H1)) (htold : Ip.path_too_big mem s now t = ok s₁) :
    s₁ = { s with host := withPaths H1 (hostPaths s₁.host) } := by
  unfold Ip.path_too_big at htold
  rw [ht] at htold
  simp only [bind_ok, Std.uncurry, lift] at htold
  split at htold
  · obtain ⟨T, hT, htold⟩ := Library.bind_ok_inv htold
    have hs := (lower_path_paths_only mem _ _ _).symm.trans hT
    rw [hT] at hs
    simp only [bind_ok] at hs
    have hTs := (Library.ok_inj hs).symm
    rw [← Library.ok_inj htold]
    exact congrArg (fun T' => { s with host := T' }) hTs
  · split at htold
    · obtain ⟨T, hT, htold⟩ := Library.bind_ok_inv htold
      have hs := (too_big6_paths_only mem _ _ _ _).symm.trans hT
      rw [hT] at hs
      simp only [bind_ok] at hs
      have hTs := (Library.ok_inj hs).symm
      rw [← Library.ok_inj htold]
      exact congrArg (fun T' => { s with host := T' }) hTs
    · rw [← Library.ok_inj htold]

/-- `release` keeps the host's path MTUs. -/
theorem release_paths (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (x : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (H : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (p : P4 × Bool × P6 × Bool) (now : U64) (k : Option (Option Refused)) :
    Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release mem { x with host := withPaths H p } now k =
      Std.bind (Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release mem { x with host := H } now k)
        (fun z => ok { z with host := withPaths z.host p }) := by
  unfold Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release
  simp only [tick_paths, Std.bind_assoc, bind_ok]
  frame_steps [v4_refused_paths_bind, v6_refused_paths_bind]

/-- A `release` that holds a datagram and answers its refusal reads its
host only through the ticked host. -/
theorem release_ticked (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    {x y : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now n1 : U64}
    {H1 : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (w : Refused) (hq : y.reasm = x.reasm)
    (hh : x.reasm.holding < x.reasm.count)
    (hx : Host.tick mem x.host now = ok (n1, H1)) (hy : Host.tick mem y.host now = ok (n1, H1)) :
    Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release mem y now (some (some w)) =
      Std.bind (Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release mem x now (some (some w)))
        (fun z => ok { y with host := z.host, reasm := z.reasm }) := by
  unfold Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release
  rw [hq]
  simp only [hh, ↓reduceIte]
  rw [hx, hy]
  frame_steps

/-- A `release` that answers no refusal keeps the host. -/
theorem release_host (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (x : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (H' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (now : U64) (k : Option (Option Refused))
    (hk : ∀ w, x.reasm.holding < x.reasm.count → k ≠ some (some w)) :
    Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release mem { x with host := H' } now k =
      Std.bind (Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release mem x now k)
        (fun z => ok { z with host := H' }) := by
  unfold Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release
  by_cases hh : x.reasm.holding < x.reasm.count
  · rcases k with _ | _ | w
    · simp only [hh, ↓reduceIte]
      frame_steps
    · simp only [hh, ↓reduceIte]
      frame_steps
    · exact absurd rfl (hk w hh)
  · simp only [hh, ↓reduceIte]
    frame_steps

/-- A `release` that answers a refusal changes only what the ticked host
owes, and the reassembly. -/
theorem release_owed_only (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    {s s' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now n1 : U64}
    {H1 : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {w : Refused}
    (hh : s.reasm.holding < s.reasm.count) (ht : Host.tick mem s.host now = ok (n1, H1))
    (hr : Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release mem s now (some (some w)) = ok s') :
    s' = { s with host := withOwed H1 (hostOwed s'.host), reasm := s'.reasm } := by
  unfold Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release at hr
  simp only [hh, ↓reduceIte] at hr
  rw [ht] at hr
  obtain ⟨h, hh1, hr⟩ := Library.bind_ok_inv hr
  obtain ⟨r, -, hr⟩ := Library.bind_ok_inv hr
  rw [← Library.ok_inj hr]
  obtain ⟨slot, -, hh1⟩ := Library.bind_ok_inv hh1
  obtain ⟨unit, -, hh1⟩ := Library.bind_ok_inv hh1
  simp only [bind_ok, Std.uncurry] at hh1
  split at hh1
  · have hs := v4_refused_owed mem H1 n1 slot.cast unit w
    rw [hh1] at hs
    simp only [bind_ok] at hs
    exact congrArg (fun T' => { s with host := T', reasm := r }) (Library.ok_inj hs)
  · have hs := v6_refused_owed mem H1 n1 slot.cast unit w
    rw [hh1] at hs
    simp only [bind_ok] at hs
    exact congrArg (fun T' => { s with host := T', reasm := r }) (Library.ok_inj hs)

end IpLayerTop
