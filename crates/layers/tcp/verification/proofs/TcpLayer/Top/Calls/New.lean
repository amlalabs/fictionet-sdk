import LayerRfc.CallForm
import TcpLayer.Effect.Tcp.SetDeviceMtu
import TcpLayer.Lemmas.Reads.NewTotal
import TcpLayer.Lemmas.Start.KeyedStart
import TcpLayer.Lemmas.Start.ResolutionWaiters
import TcpLayer.Top.Calls.NewRowRuns
import TcpLayer.Top.Calls.Relation

/-! # The constructor: `Tcp::new`, then the cookie key, then the device's IP MTU

`net` makes a host with `Tcp::new` and installs the cookie key it has, if any
(`crates/net/src/iface/owned.rs`, `crates/net/src/iface/arenas.rs`, both named `tcp_layer`); the stack then puts
the host on its device with `set_device_mtu` before any other call. `startTcp` is these three
calls. Its input holds everything the caller chooses. The device's IP MTU is 0 (no device yet) or
one `Link::new` takes, 68 to 65535 (`MIN_DEVICE_MTU`, `MAX_DEVICE_MTU` in `crates/layers/link/src/lib.rs`):
`Stack::new` answers `None` for any other. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostCalls TcpLayerTopInv TcpLayerTopJoin

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type}

/-- An IP MTU TCP starts on: none yet, or a device's. -/
def StartMtu : Type := { m : U32 // m = 0#u32 ∨ (68 ≤ m.val ∧ m.val ≤ 65535) }

/-- Everything a caller gives a new TCP host. -/
structure TcpInit (M Bf Rn Rw Ow : Type) where
  config : memory.Config
  arenas : memory.Arenas M Bf Rn Rw Ow
  key : Std.Array U8 32#usize
  cookieKey : Option TcpCookieKey
  deviceMtu : StartMtu

/-- What the host is made with: the configuration, and the places of each row's run table. -/
noncomputable abbrev TcpInit.host (mem : memory.Memory M Bf Rn Rw Ow) (c : TcpInit M Bf Rn Rw Ow) : TcpHostConfig :=
  tcpHostConfig mem c.config c.arenas.rows

/-- `Tcp::new`, `Tcp::set_cookie_key` when there is a key, `Tcp::set_device_mtu`. -/
def startTcp (mem : memory.Memory M Bf Rn Rw Ow) (c : TcpInit M Bf Rn Rw Ow) :
    Result (Option (Tcp M Bf Rn Rw Ow)) := do
  let made ← Tcp.new mem c.config c.arenas c.key
  match made with
  | none => ok none
  | some made =>
    let keyed ← match c.cookieKey with
      | none => ok made
      | some k => Tcp.set_cookie_key mem made { seed := k }
    let placed ← Tcp.set_device_mtu mem keyed c.deviceMtu.val
    ok (some placed)

/-- **TCP starts.** Whatever it is given the constructor returns; a host it gives is related to
the empty log with nothing crossed. When it gives one is `startTcp_some_iff`. -/
theorem tcp_starts (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (counts : Counts mem) :
    Starts (startTcp mem)
      (fun c s log h => TcpRel mem laws (c.host mem) c.key c.cookieKey c.deviceMtu.val s log h) := by
  intro c
  obtain ⟨o, made, -⟩ := new_answers laws counts c.config c.arenas c.key
  cases o with
  | none => exact ⟨none, by simp only [startTcp, made, bind_ok], nofun⟩
  | some s₀ =>
    obtain ⟨s₁, installed⟩ : ∃ s₁, TcpLayerTopStart.InstallsCookieKey mem s₀ s₁ c.cookieKey := by
      cases c.cookieKey with
      | none => exact ⟨s₀, rfl⟩
      | some k => exact ⟨_, TcpEffect.set_cookie_key_eq mem s₀ { seed := k }⟩
    have placed : Tcp.set_device_mtu mem s₁ c.deviceMtu.val =
        ok { s₁ with device_mtu := c.deviceMtu.val } := TcpEffect.Tcp.set_device_mtu_eq mem s₁ _
    refine ⟨some { s₁ with device_mtu := c.deviceMtu.val }, ?_, ?_⟩
    · simp only [startTcp, made, bind_ok]
      cases chosen : c.cookieKey with
      | none =>
        rw [chosen] at installed
        obtain rfl : s₁ = s₀ := installed
        simp only [bind_ok, placed]
      | some k =>
        rw [chosen] at installed
        have run : Tcp.set_cookie_key mem s₀ { seed := k } = ok s₁ := installed
        simp only [run, bind_ok, placed]
    · intro s same
      obtain rfl := Option.some.inj same
      have rowsSame : s₁.rows = s₀.rows := by
        cases chosen : c.cookieKey with
        | none =>
          rw [chosen] at installed
          exact congrArg Tcp.rows (show s₁ = s₀ from installed)
        | some k =>
          rw [chosen] at installed
          have run : Tcp.set_cookie_key mem s₀ { seed := k } = ok s₁ := installed
          rw [TcpEffect.set_cookie_key_eq] at run
          obtain rfl := Library.ok_inj run
          rfl
      have untagged : TcpLayerTop.RowsUntagged mem s₁.rows :=
        rowsSame ▸ TcpLayerTop.RowsUntagged.of_new laws.rows made
      exact OpenResolutionRelWithSettle.start (laws := laws)
        (TcpLayerTopStart.tcp_new_inv_plus_keyed mem laws.buf laws.runs laws.rows laws.owed c.config
          c.arenas c.key s₀ s₁ made c.cookieKey c.deviceMtu.val installed _ placed
          c.deviceMtu.property)
        (untagged.on_device placed) (new_rowRuns laws made installed placed)

/-- The constructor gives a host exactly when the configuration and the arenas fit (`Fits`). -/
theorem startTcp_some_iff (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (counts : Counts mem) (c : TcpInit M Bf Rn Rw Ow) :
    ∃ o, startTcp mem c = ok o ∧ (o.isSome = true ↔ Fits mem c.config c.arenas) := by
  obtain ⟨o, made, fits⟩ := new_answers laws counts c.config c.arenas c.key
  cases o with
  | none => exact ⟨none, by simp only [startTcp, made, bind_ok], fits⟩
  | some s₀ =>
    have kept : Fits mem c.config c.arenas := fits.mp rfl
    cases chosen : c.cookieKey with
    | none =>
      exact ⟨some { s₀ with device_mtu := c.deviceMtu.val },
        by simp only [startTcp, made, chosen, bind_ok, TcpEffect.Tcp.set_device_mtu_eq], fun _ => kept, fun _ => rfl⟩
    | some k =>
      exact ⟨some { TcpEffect.keyed s₀ { seed := k } with device_mtu := c.deviceMtu.val }, by
        simp only [startTcp, made, chosen, bind_ok, TcpEffect.set_cookie_key_eq, TcpEffect.Tcp.set_device_mtu_eq],
        fun _ => kept, fun _ => rfl⟩

end TcpTop
