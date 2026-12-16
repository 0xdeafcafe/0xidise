pub fn compile_and_run(name: &str, src: &str) {
    let dir = std::env::temp_dir().join(format!("oxidise-{name}-{}", std::process::id()));
    std::fs::create_dir(&dir).unwrap();
    let exe = dir.join("check");
    let file = dir.join("check.rs");
    std::fs::write(&file, src).unwrap();
    let status =
        std::process::Command::new(std::env::var_os("RUSTC").unwrap_or_else(|| "rustc".into()))
            .arg("--edition=2024")
            .arg(&file)
            .arg("-o")
            .arg(&exe)
            .status()
            .unwrap();
    assert!(status.success());
    assert!(std::process::Command::new(&exe).status().unwrap().success());
    std::fs::remove_file(file).unwrap();
    std::fs::remove_file(exe).unwrap();
    std::fs::remove_dir(dir).unwrap();
}
