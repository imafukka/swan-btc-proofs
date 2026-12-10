# Swan-BTC verification files

Companion files for *Retiming the SHA-256 Round for Bitcoin Block Headers*.

## Check the mathematical model

With Python 3 and Lean 4.36.0 available, run from the repository root

```sh
python3 audit_pipeline.py
python3 check_header_model.py
```

The audit compiles the two Lean modules in a temporary directory and prints the axioms of every public theorem. `BitcoinPipeline.lean` proves the one-step round invariant, the block-boundary identities and the arithmetic lemmas. `Lag2Compression.lean` proves that filling the delayed banks, iterating their update, reading out the eight words and applying feed-forward gives the standard round model's result after 64 rounds, for any incoming chaining state and common schedule. The Python check exercises padding and double hashing on the Genesis header and 2,000 seeded headers.

## Check the arithmetic circuits

```sh
yosys -s eda/verify_ling_yosys.ys
```

Yosys compares the four published arithmetic modules with behavioral addition and subtraction. Full-netlist sequential equivalence remains open. Logic depth and register transitions characterize the tested implementations. Delay and energy figures in the historical silicon data sheet are model assumptions and projections. Physical timing and energy per hash remain unmeasured.

## Other project materials

The separate Rust R1CS and Bitcoin Script experiments can be run with `cargo run --release --manifest-path zk_btc/Cargo.toml`. Their constant-specialized comparisons and the associated grant proposal are described in [the project note](GRANT_PROPOSAL_ZK_BITVM2.md).

## Commercial ASIC RTL licensing

The full synthesizable core and reference RTL are available separately under commercial PDK evaluation or production IP licenses. USDT, USDC and BTC settlement is supported. See the [silicon data sheet](SHOWCASE_SILICON_DATASHEET.md) for licensing tiers.

Telegram: @imafukka  
imafukka@proton.me
