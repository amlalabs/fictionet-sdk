//! The general TCP receive updates and their proved prediction call sites.

use std::collections::BTreeSet;
use std::fs;
use std::io::{self, Write};
use std::path::Path;

use syn::buffer::{Cursor, TokenBuffer};
use syn::token::{Paren, Token};
use syn::visit::{self, Visit};
use syn::{Expr, Macro, Type};

use super::{text, twins};

#[derive(Clone, Copy)]
struct Proof {
    file: &'static str,
    theorem: &'static str,
}

const ROUTE: Proof = Proof {
    file: "Lemmas/Data/Take/Predicted.lean",
    theorem: "take_route",
};
const REVERSE_ROUTE: Proof = Proof {
    file: "Lemmas/Data/Take/PredictedRev.lean",
    theorem: "take_route_rev",
};
const STATE_ACK: Proof = Proof {
    file: "Lemmas/Data/Take/Predicted/AckStateRoute.lean",
    theorem: "ack_state_route",
};
const ROW_DATA: Proof = Proof {
    file: "Lemmas/Data/General/Predicted.lean",
    theorem: "arrive_open_predicted_data_eq_general",
};
const ROW_ACK: Proof = Proof {
    file: "Lemmas/Data/General/Predicted.lean",
    theorem: "arrive_open_predicted_ack_eq_general",
};

struct Site {
    file: &'static str,
    caller: &'static str,
    callee: &'static str,
    proofs: &'static [Proof],
}

// Each entry permits exactly one call. The row dispatcher has its own
// previously proved Established data and ACK branches.
const SITES: &[Site] = &[
    Site {
        file: "arrive.rs",
        caller: "Conn::arrive_text",
        callee: "take_text",
        proofs: &[],
    },
    Site {
        file: "arrive.rs",
        caller: "Conn::take_text",
        callee: "text_taken",
        proofs: &[],
    },
    Site {
        file: "arrive.rs",
        caller: "Conn::accept_ack",
        callee: "take_window",
        proofs: &[],
    },
    Site {
        file: "arrive.rs",
        caller: "Conn::accept_ack",
        callee: "after_ack",
        proofs: &[],
    },
    Site {
        file: "arrive.rs",
        caller: "Conn::arrive_open",
        callee: "text_taken",
        proofs: &[ROW_DATA],
    },
    Site {
        file: "arrive.rs",
        caller: "Conn::arrive_open",
        callee: "take_window",
        proofs: &[ROW_ACK],
    },
    Site {
        file: "lib.rs",
        caller: "Tcp::take_predicted",
        callee: "text_taken",
        proofs: &[ROUTE, REVERSE_ROUTE],
    },
    Site {
        file: "lib.rs",
        caller: "Tcp::take_predicted",
        callee: "take_window",
        proofs: &[ROUTE, REVERSE_ROUTE],
    },
    Site {
        file: "lib.rs",
        caller: "Tcp::take_predicted_state_ack",
        callee: "take_window",
        proofs: &[STATE_ACK],
    },
    Site {
        file: "lib.rs",
        caller: "Tcp::take_predicted_state_ack",
        callee: "after_ack",
        proofs: &[STATE_ACK],
    },
];

pub(super) fn proved_host_prediction(name: &str) -> bool {
    SITES.iter().any(|site| {
        site.file == "lib.rs"
            && site.caller.strip_prefix("Tcp::") == Some(name)
            && !site.proofs.is_empty()
    })
}

pub(super) fn proved_row_prediction(left: &str, right: &str) -> bool {
    (left, right) == ("arrive_open", "arrive_open_general")
        && SITES.iter().any(|site| {
            site.file == "arrive.rs"
                && site.caller == "Conn::arrive_open"
                && site
                    .proofs
                    .iter()
                    .any(|proof| proof.theorem == ROW_DATA.theorem)
        })
        && SITES.iter().any(|site| {
            site.file == "arrive.rs"
                && site.caller == "Conn::arrive_open"
                && site
                    .proofs
                    .iter()
                    .any(|proof| proof.theorem == ROW_ACK.theorem)
        })
}

struct Calls {
    scope: Vec<String>,
    found: Vec<(String, String)>,
}

impl Calls {
    fn within(&mut self, name: String, visit: impl FnOnce(&mut Self)) {
        self.scope.push(name);
        visit(self);
        self.scope.pop();
    }

    fn record(&mut self, ident: &syn::Ident) {
        if let Some(site) = SITES.iter().find(|site| ident == site.callee) {
            self.found
                .push((self.scope.join("::"), site.callee.to_owned()));
        }
    }

    // Macro arguments such as matches! can contain calls alongside Rust
    // patterns. Their token trees preserve call punctuation and literals.
    fn macro_calls(&mut self, mut cursor: Cursor<'_>) {
        let mut declaration = false;
        while let Some((_, next)) = cursor.token_tree() {
            if let Some((group, _, _, _)) = cursor.any_group() {
                self.macro_calls(group);
            }
            if let Some((ident, after)) = cursor.ident() {
                if !declaration && Paren::peek(after) {
                    self.record(&ident);
                }
                declaration = ident == "fn";
            } else {
                declaration = false;
            }
            cursor = next;
        }
    }
}

impl<'ast> Visit<'ast> for Calls {
    fn visit_item_fn(&mut self, item: &'ast syn::ItemFn) {
        if !twins::test_only(&item.attrs) {
            self.within(item.sig.ident.to_string(), |visitor| {
                visit::visit_item_fn(visitor, item);
            });
        }
    }

    fn visit_item_impl(&mut self, item: &'ast syn::ItemImpl) {
        if !twins::test_only(&item.attrs) {
            let name = match (item.trait_.is_none(), item.self_ty.as_ref()) {
                (true, Type::Path(ty)) => ty
                    .path
                    .segments
                    .last()
                    .map_or_else(String::new, |segment| segment.ident.to_string()),
                _ => String::new(),
            };
            self.within(name, |visitor| visit::visit_item_impl(visitor, item));
        }
    }

    fn visit_impl_item_fn(&mut self, item: &'ast syn::ImplItemFn) {
        if !twins::test_only(&item.attrs) {
            self.within(item.sig.ident.to_string(), |visitor| {
                visit::visit_impl_item_fn(visitor, item);
            });
        }
    }

    fn visit_item_mod(&mut self, item: &'ast syn::ItemMod) {
        if !twins::test_only(&item.attrs) {
            self.within(item.ident.to_string(), |visitor| {
                visit::visit_item_mod(visitor, item);
            });
        }
    }

    fn visit_item_macro(&mut self, item: &'ast syn::ItemMacro) {
        if !twins::test_only(&item.attrs) {
            let name = item.ident.as_ref().map_or_else(
                || item.mac.path.segments.last().unwrap().ident.to_string(),
                ToString::to_string,
            );
            self.within(name, |visitor| visit::visit_item_macro(visitor, item));
        }
    }

    fn visit_expr_block(&mut self, expr: &'ast syn::ExprBlock) {
        if !twins::test_only(&expr.attrs) {
            visit::visit_expr_block(self, expr);
        }
    }

    fn visit_expr_macro(&mut self, expr: &'ast syn::ExprMacro) {
        if !twins::test_only(&expr.attrs) {
            visit::visit_expr_macro(self, expr);
        }
    }

    fn visit_stmt_macro(&mut self, stmt: &'ast syn::StmtMacro) {
        if !twins::test_only(&stmt.attrs) {
            visit::visit_stmt_macro(self, stmt);
        }
    }

    fn visit_local(&mut self, local: &'ast syn::Local) {
        if !twins::test_only(&local.attrs) {
            visit::visit_local(self, local);
        }
    }

    fn visit_expr_method_call(&mut self, expr: &'ast syn::ExprMethodCall) {
        if !twins::test_only(&expr.attrs) {
            self.record(&expr.method);
            visit::visit_expr_method_call(self, expr);
        }
    }

    fn visit_expr_call(&mut self, expr: &'ast syn::ExprCall) {
        if !twins::test_only(&expr.attrs) {
            if let Expr::Path(path) = expr.func.as_ref()
                && let Some(segment) = path.path.segments.last()
            {
                self.record(&segment.ident);
            }
            visit::visit_expr_call(self, expr);
        }
    }

    fn visit_macro(&mut self, mac: &'ast Macro) {
        self.macro_calls(TokenBuffer::new2(mac.tokens.clone()).begin());
    }
}

fn check_proof(root: &Path, proof: Proof, out: &mut impl Write) -> io::Result<bool> {
    let path = root
        .join("crates/layers/tcp/verification/proofs/TcpLayer")
        .join(proof.file);
    let exists = fs::exists(&path)?
        && text::lean(&fs::read_to_string(&path)?)
            .0
            .lines()
            .any(|line| {
                let mut words = line.split_whitespace();
                matches!(words.next(), Some("theorem" | "lemma"))
                    && words.next() == Some(proof.theorem)
            });
    if !exists {
        writeln!(
            out,
            "error: tcp one receive path: missing equivalence theorem {} in {}",
            proof.theorem,
            text::shown(root, &path)
        )?;
    }
    Ok(exists)
}

pub fn check(root: &Path, out: &mut impl Write) -> io::Result<bool> {
    let source = root.join("crates/layers/tcp/src");
    let mut unseen: BTreeSet<usize> = (0..SITES.len()).collect();
    let mut held = true;
    for path in text::files(&source, "rs")? {
        let file = text::shown(&source, &path);
        if file.split('/').any(|part| part == "tests")
            || file.ends_with("_tests.rs")
            || file == "tests.rs"
        {
            continue;
        }
        let display = text::shown(root, &path);
        let parsed = syn::parse_file(&fs::read_to_string(&path)?)
            .map_err(|error| io::Error::other(format!("{display}: {error}")))?;
        if twins::test_only(&parsed.attrs) {
            continue;
        }
        let mut calls = Calls {
            scope: Vec::new(),
            found: Vec::new(),
        };
        calls.visit_file(&parsed);
        for (caller, callee) in calls.found {
            let permitted = SITES.iter().position(|site| {
                site.file == file && site.caller == caller && site.callee == callee
            });
            if !permitted.is_some_and(|site| unseen.remove(&site)) {
                held = false;
                writeln!(
                    out,
                    "error: tcp one receive path: unexpected or repeated {callee} call in {display} {caller}"
                )?;
            }
        }
    }
    for index in unseen {
        let Site {
            file,
            caller,
            callee,
            ..
        } = SITES[index];
        held = false;
        writeln!(
            out,
            "error: tcp one receive path: missing {callee} call in crates/layers/tcp/src/{file} {caller}"
        )?;
    }
    let mut checked = BTreeSet::new();
    for site in SITES {
        for proof in site.proofs {
            if checked.insert(proof.theorem) {
                held &= check_proof(root, *proof, out)?;
            }
        }
    }
    if held {
        writeln!(
            out,
            "tcp one receive path: general updates and proved prediction call sites"
        )?;
    }
    Ok(held)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn counts_calls_across_lines_and_macro_arguments() {
        let parsed = syn::parse_file(
            r#"
            impl Conn {
                fn accept_ack(&mut self) {
                    // self.take_window();
                    let _ = "Self::take_window(self)";
                    #[cfg(test)]
                    self.text_taken();
                    Self::
                        take_window(self);
                    let _ = matches!(self
                        .after_ack(), Step::Go);
                }

                #[cfg(all(test, feature = "trace"))]
                fn test_only(&mut self) {
                    self.take_window();
                }

                #[cfg(all(not(test), feature = "trace"))]
                fn production(&mut self) {
                    self.take_window();
                }
            }
            "#,
        )
        .unwrap();
        let mut calls = Calls {
            scope: Vec::new(),
            found: Vec::new(),
        };
        calls.visit_file(&parsed);
        assert_eq!(
            calls
                .found
                .iter()
                .map(|(caller, callee)| (caller.as_str(), callee.as_str()))
                .collect::<Vec<_>>(),
            [
                ("Conn::accept_ack", "take_window"),
                ("Conn::accept_ack", "after_ack"),
                ("Conn::production", "take_window"),
            ],
        );
    }
}
